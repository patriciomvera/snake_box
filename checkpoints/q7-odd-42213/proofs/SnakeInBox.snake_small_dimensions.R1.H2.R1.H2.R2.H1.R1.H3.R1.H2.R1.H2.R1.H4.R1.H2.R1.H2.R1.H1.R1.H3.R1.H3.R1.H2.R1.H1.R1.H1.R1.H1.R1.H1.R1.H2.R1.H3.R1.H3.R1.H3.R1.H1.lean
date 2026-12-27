import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s2598879 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (lf 126455515512999) (lf 14966989007) (lf 16980484269)) (node (node (lf 95117487743109) (lf 2080894) (lf 95117487743109) (lf 95117487743109)) (lf 12819226791) (lf 1761367) (lf 2007267)) (node (lf 12147925125) (lf 101716906541208) (lf 139103322218715) (lf 141304224653533)) (node (lf 14832607373) (lf 6912925767) (lf 23757373539) (lf 3162395))) (node (node (node (lf 10000343173) (lf 3309947) (lf 10000343173) (lf 10000343173)) (lf 101716705222821) (lf 62128917192781) (lf 140203907735783)) (node (node (lf 13892706439) (lf 136354475212896) (lf 13892706439) (lf 13892706439)) (lf 3288670225) (lf 9076770979996205891734) (lf 16712114389)) (node (lf 14429642887) (lf 12550824091) (lf 1826911) (lf 141304358985967)) (node (lf 999903581619568790) (lf 7047094343) (lf 495453140528414758) (lf 3326247))) (node (node (node (lf 10134560903) (lf 116558433779736) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 1080987069898670224) (lf 62129722695729)) (node (lf 3422740499) (lf 3557187603) (lf 1117015867454570648) (lf 141303956185273)) (node (lf 119309428007063) (lf 139100905971885) (lf 15101321431) (lf 141304358969569)) (node (lf 10805780625) (lf 14631420108) (lf 8121032807) (lf 3326271))) (node (node (node (lf 22541666230281) (lf 1474612) (lf 22541666230281) (lf 22541666230281)) (lf 15906349229) (lf 51132995510293) (lf 141303419117745)) (node (lf 46732801122309) (lf 103916265447603) (lf 16846119067) (lf 16980599003)) (node (lf 1794203) (lf 4161241136) (lf 53332622934096) (lf 3252619)) (node (lf 11611185285) (lf 13758931085) (lf 16712016041) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (lf 22542605918217) (lf 16040714439) (lf 1957999)) (node (node (lf 11610988677) (lf 131955623329876) (lf 11610988677) (lf 11610988677)) (lf 16040583343) (lf 51682885648454) (lf 2023651)) (node (lf 7822230218758660702340) (lf 4228358203) (lf 16980353243) (lf 9445872513900345131196)) (node (lf 990895282853200012) (lf 56630687883271) (lf 15637979301) (lf 3293473))) (node (node (node (lf 13221601413) (lf 1179664) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034123428) (lf 7583965201) (lf 140203907735727)) (node (node (lf 2951695242168969052168) (lf 136354877866086) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 91882494582086001678942224) (lf 136903762043093) (lf 16980549813)) (node (lf 13745439023113) (lf 4094124085) (lf 69825498701911) (lf 141304358887615)) (node (lf 1318945) (lf 57179973926980) (lf 127008828350631) (lf 3260715))) (node (node (node (lf 13355835527) (lf 131951596797976) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 6107603027) (lf 4169459615997977296944)) (node (lf 12013723795) (lf 12550824083) (lf 6241869907) (lf 9445854497302812229816)) (node (lf 119309428007061) (lf 1564735) (lf 140202699612375) (lf 141304224686305)) (node (lf 1351717) (lf 7315529805) (lf 66528037642281) (lf 3293509))) (node (node (node (lf 79790579942186610048679940) (lf 126455917625396) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719399) (lf 50583239688212) (lf 9445818464107209818288)) (node (lf 10268876947) (lf 103916265447573) (lf 68725987057755) (lf 16846119099)) (node (lf 14698373275) (lf 1613893) (lf 141302345490649) (lf 3326211)) (node (lf 25841275035655) (lf 1695823) (lf 68727060930637) (lf 3277149)))) (node (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (lf 468396903785332744) (lf 16040714383) (lf 69826572574799)) (node (node (lf 1171471) (lf 123159664394326) (lf 1171471) (lf 1171471)) (lf 3288719401) (lf 119311441748167) (lf 2056403)) (node (lf 1252013892092182534) (lf 4501284810151336230938) (lf 139103322218701) (lf 9445872510601273245884)) (node (lf 14966595739) (lf 127007486173319) (lf 1062977070576468132) (lf 3227941))) (node (node (node (lf 7231862348606289805445) (lf 126453501706256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034107016) (lf 123709085573265) (lf 131407143362735)) (node (node (lf 7674638256168252850316) (lf 138554572243056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318390276241) (lf 136903762043033) (lf 17114800375)) (node (lf 17593863946248) (lf 8389107765) (lf 12913153249393756520526) (lf 9445881521099733975230)) (node (lf 6509830161) (lf 57179973910536) (lf 8781695141208057757862) (lf 3211569))) (node (node (node (lf 7305658333200028598407) (lf 98967321215016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3984766962290204639244) (lf 14430150867) (lf 132507192107217)) (node (lf 7748434236364146507923) (lf 33538661834773) (lf 6376087579) (lf 2056315)) (node (lf 7969714099905612644488) (lf 17114325179) (lf 14967038159) (lf 1157564759124345056)) (node (lf 1315079681447600132) (lf 6241755149) (lf 16175145191) (lf 3342663))) (node (node (node (lf 84122371432581) (lf 139650057355316) (lf 84122371432581) (lf 84122371432581)) (lf 7449468967) (lf 121510599237829) (lf 1007699)) (node (lf 14295408787) (lf 9002857885867424759956) (lf 68725987057741) (lf 68726792364093)) (node (lf 14832328853) (lf 14295867589) (lf 141302345441441) (lf 3178773)) (node (lf 1324083581899038726) (lf 6375989319) (lf 1639378441399271468) (lf 3244383)))) (node (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (lf 101716168335525) (lf 7583965263) (lf 69826438291503)) (node (node (lf 11745239183) (lf 138552827412566) (lf 11745239183) (lf 11745239183)) (lf 3288703017) (lf 122609976533143) (lf 1728691)) (node (lf 10268893319) (lf 16845873339) (lf 14832804045) (lf 69827176546398)) (node (lf 14966841499) (lf 126457663250566) (lf 1892455) (lf 3162407))) (node (node (node (lf 4764803079) (lf 139647641436176) (lf 4764803079) (lf 4764803079)) (lf 1433773) (lf 132505178579089) (lf 1144045712428351662)) (node (node (lf 1543675923) (lf 139654889193596) (lf 1543675923) (lf 1543675923)) (lf 1080961229026328744) (lf 136904298930329) (lf 17114783959)) (node (lf 101715631349911) (lf 12685107381) (lf 140202833862875) (lf 141304359002361)) (node (lf 1843361) (lf 181425459019852) (lf 1908841) (lf 3277117))) (node (node (node (lf 2751537159) (lf 126455112319016) (lf 2751537159) (lf 2751537159)) (lf 12684992677) (lf 14430134419) (lf 141303419347153)) (node (lf 46732801122323) (lf 32988906012692) (lf 14832853147) (lf 8523833435)) (node (lf 155035032051730) (lf 4228358177) (lf 1843297) (lf 3187075)) (node (lf 12148088997) (lf 15906513101) (lf 132506789404841) (lf 3260747))) (node (node (node (lf 684626317392527492) (lf 1884262) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879702695) (lf 9003002018649834406036) (lf 679987)) (node (lf 14295441557) (lf 101716973658265) (lf 12839492374438441861196) (lf 68726725247036)) (node (lf 10805747853) (lf 116561924366468) (lf 9445746397716005126304) (lf 3227927)) (node (lf 127005338443943) (lf 6375989263) (lf 139104396091597) (lf 3162467))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 155653) (lf 155653)) (lf 1035923583082487942) (lf 16040730831) (lf 15906480301)) (node (node (lf 112709673787525) (lf 117661971955796) (lf 112709673787525) (lf 112709673787525)) (lf 11745419407) (lf 52232641470535) (lf 2007251)) (node (lf 14295408773) (lf 136351858458792) (lf 15101305051) (lf 141304224653501)) (node (lf 846764701211852940) (lf 5839052807) (lf 1892579) (lf 3195163))) (node (node (node (lf 11074084997) (lf 83572547584016) (lf 11074084997) (lf 11074084997)) (lf 101716168319113) (lf 53331750395921) (lf 132507192058063)) (node (node (lf 13892968591) (lf 138553498501216) (lf 13892968591) (lf 13892968591)) (lf 7583703081) (lf 9076798002144061472918) (lf 16712114357)) (node (lf 963853893275631750) (lf 16845856923) (lf 53332690034775) (lf 141304358985951)) (node (lf 999903581619568782) (lf 5436399625) (lf 468430992672604198) (lf 3162411))) (node (node (node (lf 11208302727) (lf 117657945423896) (lf 11208302727) (lf 11208302727)) (lf 3288703013) (lf 1080987069898653840) (lf 62129722499121)) (node (lf 10134659219) (lf 1378133375302656018) (lf 1117015867454554264) (lf 141303956054201)) (node (lf 101715631349909) (lf 16980091061) (lf 140202833862863) (lf 141304358904033)) (node (lf 15100813465) (lf 1679437) (lf 66527500754985) (lf 3350935))) (node (node (node (lf 1677860873) (lf 116560312827956) (lf 1677860873) (lf 1677860873)) (lf 15906218125) (lf 50583239802948) (lf 9445818464107210014928)) (node (lf 10182836929063844724740) (lf 101716973740197) (lf 9224371956933029675162) (lf 16980598971)) (node (lf 12550627475) (lf 4161241120) (lf 53332622934048) (lf 3260675)) (node (lf 12148056197) (lf 15906611405) (lf 136905372803241) (lf 3293521)))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 1204357) (lf 1204357)) (lf 26940786663433) (lf 13893165199) (lf 69826572574823)) (node (node (lf 13758472325) (lf 136353669906516) (lf 13758472325) (lf 13758472325)) (lf 16040452239) (lf 51682885648406) (lf 2023635)) (node (lf 1237015) (lf 4094124083) (lf 123709890928845) (lf 9445872513900345000124)) (node (lf 990895282450497676) (lf 12027736550504854511622) (lf 15906414757) (lf 3326241))) (node (node (node (lf 11074183301) (lf 116557896908816) (lf 11074183301) (lf 11074183301)) (lf 8560081976655523119240) (lf 62128917192721) (lf 132507191861423)) (node (node (lf 6493974569610265067656) (lf 138553901154406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 119311441764505) (lf 2007253)) (node (lf 18143619751945) (lf 8389107771) (lf 69825498701903) (lf 141304358756543)) (node (lf 2214797329) (lf 43985163288584) (lf 131407143297191) (lf 3309867))) (node (node (node (lf 11208417415) (lf 136349643374616) (lf 11208417415) (lf 11208417415)) (lf 4094009381) (lf 5704933395) (lf 508967238012370992)) (node (lf 14161207443) (lf 102266662445202) (lf 8255152219) (lf 9187586568371679461560)) (node (lf 119309428072601) (lf 8523341883) (lf 14967070935) (lf 141303956250849)) (node (lf 29140078370853) (lf 6241755205) (lf 7584161833) (lf 3342661))) (node (node (node (lf 84122371432583) (lf 131953475846196) (lf 84122371432583) (lf 84122371432583)) (lf 4228259887) (lf 119311307530437) (lf 9445818464106941382832)) (node (lf 99516071190675) (lf 101716973625493) (lf 68725718605909) (lf 1144052860663316666)) (node (lf 12684894363) (lf 5704884293) (lf 123709890961617) (lf 3350935)) (node (lf 56628003282983) (lf 5436465223) (lf 68727060930605) (lf 3293533)))) (node (node (node (node (lf 1409359877) (lf 3244399) (lf 1409359877) (lf 1409359877)) (lf 468400752277372936) (lf 8781650092566125265038) (lf 69826572574767)) (node (node (lf 9731956871) (lf 126458199326806) (lf 9731956871) (lf 9731956871)) (lf 62125695688745) (lf 122610110881991) (lf 2056371)) (node (lf 1252047976952643590) (lf 12819341499) (lf 15101305037) (lf 2089087)) (node (lf 12819112087) (lf 127008023044231) (lf 1099005867595432100) (lf 3260709))) (node (node (node (lf 1105927) (lf 131951059927056) (lf 1105927) (lf 1105927)) (lf 385069) (lf 132505178595473) (lf 140203773255855)) (node (node (lf 7674638256168252850312) (lf 139654083887216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833321) (lf 136904298930389) (lf 16712130791)) (node (lf 17593863929864) (lf 8389107757) (lf 12913288357932669026382) (lf 9445881521099197104318)) (node (lf 1297089471455625232) (lf 647245) (lf 9076843046387410583718) (lf 3195187))) (node (node (node (lf 1122313) (lf 1376296) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 14698586323) (lf 132507192107185)) (node (lf 1220629) (lf 29140480991253) (lf 4501428942933745877018) (lf 8523849851)) (node (lf 7969822190145161576596) (lf 17114325167) (lf 17114587351) (lf 1157564758855909600)) (node (lf 99517413531813) (lf 3984911095072614285324) (lf 16712016103) (lf 3162443))) (node (node (node (lf 92918464454789) (lf 1736788) (lf 92918464454789) (lf 92918464454789)) (lf 4228243471) (lf 119311307415701) (lf 1007667)) (node (lf 117110136283283) (lf 9002839869819446395028) (lf 68725718556749) (lf 68727664902236)) (node (lf 12684845197) (lf 117111747289221) (lf 9445746397716005191888) (lf 3277077)) (node (lf 1324114368224616454) (lf 7449731143) (lf 16980517101) (lf 3293535)))) (node (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (lf 101716705222823) (lf 62128917192783) (lf 13503521126143398363182)) (node (node (lf 13892722831) (lf 139652339056726) (lf 13892722831) (lf 13892722831)) (lf 62125695672361) (lf 9076798002144061571270) (lf 9224480056518695862450)) (node (lf 14429659287) (lf 12819325107) (lf 16980353237) (lf 69827176546366)) (node (lf 12819030159) (lf 5436399685) (lf 61029808365607) (lf 3211559))) (node (node (node (lf 2617434119) (lf 92369177608216) (lf 2617434119) (lf 2617434119)) (lf 1532077) (lf 132506252353681) (lf 1974385)) (node (lf 3422724115) (lf 1080961229026328720) (lf 1117015867454570708) (lf 16577781975)) (node (lf 119307817394327) (lf 139100906021045) (lf 15101321435) (lf 141304359002353)) (node (lf 10805780625) (lf 1695949) (lf 66528037642343) (lf 3211583))) (node (node (node (lf 22541666164741) (lf 131952670539816) (lf 22541666164741) (lf 22541666164741)) (lf 11611185293) (lf 14698569875) (lf 141303419347121)) (node (lf 29138736029701) (lf 29140413874196) (lf 16846151899) (lf 8523833403)) (node (lf 155037179535378) (lf 4228259873) (lf 53332690051153) (lf 3195139)) (node (lf 11342749829) (lf 14027432077) (lf 136904835915945) (lf 3293515))) (node (node (node (lf 756683911430455428) (lf 1966192) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819243183) (lf 9002984002601856041108) (lf 67076786634802)) (node (lf 99516071190661) (lf 136901614280873) (lf 12839492372788973043788) (lf 141304224768237)) (node (lf 12684894357) (lf 1630279) (lf 9445746397715736690848) (lf 3277079)) (node (lf 127004935774343) (lf 7449731087) (lf 139104396091565) (lf 3195235))))) (node (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (lf 126455515504774) (lf 14027448463) (lf 139104127393965)) (node (node (lf 11611021453) (lf 123159530176596) (lf 11611021453) (lf 11611021453)) (lf 16040452263) (lf 47834326425623) (lf 2007219)) (node (lf 14295670933) (lf 136351858458776) (lf 139103053766869) (lf 141304224522429)) (node (lf 990879889287708812) (lf 6912794631) (lf 15906709701) (lf 3244315))) (node (node (node (lf 13221568645) (lf 92368640737296) (lf 13221568645) (lf 13221568645)) (lf 128105521160329) (lf 7584096337) (lf 132507192058031)) (node (node (lf 927837190414786694) (lf 139653010145376) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695639569) (lf 9076798001593970114710) (lf 2072821)) (node (lf 1253401) (lf 9224227824150620029082) (lf 69825498701915) (lf 141304358953199)) (node (lf 999903581619536014) (lf 5436383241) (lf 495453140528185382) (lf 3195179))) (node (node (node (lf 13355786375) (lf 123155503644696) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 1728595) (lf 508967238281003088)) (node (lf 12013707411) (lf 12550840499) (lf 1794139) (lf 9445854497302812360920)) (node (lf 101715094446217) (lf 16980091053) (lf 15101321423) (lf 141304224751857)) (node (lf 15100813457) (lf 5436448837) (lf 7047274537) (lf 3178821))) (node (node (node (lf 2751602697) (lf 117659824472116) (lf 2751602697) (lf 2751602697)) (lf 8707709976289488437388) (lf 50583239802900) (lf 9445818464107210014896)) (node (lf 10182981044251920580612) (lf 101716973740181) (lf 1810525) (lf 17114816731)) (node (lf 14698111123) (lf 4161142816) (lf 53332622835744) (lf 3293443)) (node (lf 810742502202318980) (lf 15906480269) (lf 1117024664621465768) (lf 3178845)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (lf 216195324652584968) (lf 16040845519) (lf 62129856897103)) (node (node (lf 13758734477) (lf 138552693194836) (lf 13758734477) (lf 13758734477)) (lf 8781505959783715618958) (lf 47834259308566) (lf 2023603)) (node (lf 47830433718291) (lf 8254890043) (lf 139103322218709) (lf 9445872513899808129212)) (node (lf 990895282853150860) (lf 127008023109831) (lf 1099008067021586628) (lf 3178789))) (node (node (node (lf 13221666949) (lf 117657408552976) (lf 13221666949) (lf 13221666949)) (lf 8560118005452542083208) (lf 101553901350691461298487312) (lf 140203773452495)) (node (node (lf 7674566190327676371080) (lf 139653412798566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849705) (lf 136904298930391) (lf 2007221)) (node (lf 17593863946260) (lf 68723570860085) (lf 69825364451415) (lf 9445881521099734106334)) (node (lf 53328528744465) (lf 57179302821896) (lf 9076870068535266394310) (lf 3326251))) (node (node (node (lf 13355901063) (lf 138548666662936) (lf 13355901063) (lf 13355901063)) (lf 7315234853) (lf 6107619411) (lf 508966138500743216)) (node (lf 12013756563) (lf 1482805) (lf 6376087635) (lf 9445854497302006923448)) (node (lf 119309428007049) (lf 8523341871) (lf 17114587355) (lf 1157564759124410608)) (node (lf 29139809902597) (lf 7315497029) (lf 8121032745) (lf 3227975))) (node (node (node (lf 92918464454791) (lf 136351522422836) (lf 92918464454791) (lf 92918464454791)) (lf 7449485359) (lf 119311307530389) (lf 9445818463007429755056)) (node (lf 117108257235091) (lf 6936804533563976614036) (lf 53332555767885) (lf 2072701)) (node (lf 10403094669) (lf 5704818693) (lf 141302345474265) (lf 3211529)) (node (lf 56627600613383) (lf 6376005711) (lf 62129722466349) (lf 3342685)))) (node (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (lf 468400752277356552) (lf 1712209) (lf 62129856700463)) (node (node (lf 96216999387271) (lf 131955757547606) (lf 96216999387271) (lf 96216999387271)) (lf 3288719377) (lf 119311441649815) (lf 1859795)) (node (lf 10268893331) (lf 12685107379) (lf 16980386013) (lf 69827243663455)) (node (lf 10403111055) (lf 126458200178887) (lf 1099008066618687652) (lf 3309861))) (node (node (node (lf 1543577607) (lf 136349106503696) (lf 1543577607) (lf 1543577607)) (lf 483373) (lf 132506252353741) (lf 1080995317645164718)) (node (node (lf 7674638256168252833928) (lf 138555109113976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833297) (lf 123709622493337) (lf 16712130775)) (node (lf 101715094462613) (lf 68723570810925) (lf 12913288357382577635406) (lf 9445881518900173848766)) (node (lf 1319065) (lf 745549) (lf 9076870068535266164902) (lf 3277107))) (node (node (node (lf 22541666164743) (lf 117659019165736) (lf 22541666164743) (lf 22541666164743)) (lf 12685025453) (lf 14295916691) (lf 141303419363537)) (node (lf 29138736029715) (lf 33538661720085) (lf 14967087323) (lf 8389615707)) (node (lf 7969822190145161576584) (lf 139650796044462) (lf 17114587343) (lf 1157563659344281824)) (node (lf 11611218085) (lf 14027432133) (lf 15638257833) (lf 3195211))) (node (node (node (lf 92919001325701) (lf 1753174) (lf 92919001325701) (lf 92919001325701)) (lf 7449600047) (lf 9003002018649834406084) (lf 811091)) (node (lf 10268876933) (lf 9002857884217955877012) (lf 12839366271999406669900) (lf 68727664902204)) (node (lf 14832328845) (lf 13758931077) (lf 8302034753247350751392) (lf 3326229)) (node (lf 1324114368627269638) (lf 5302181903) (lf 16175177933) (lf 3318163)))) (node (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (lf 101716168335497) (lf 6510223437) (lf 13503584177088541343790)) (node (node (lf 113811198713999) (lf 126458870415456) (lf 113811198713999) (lf 113811198713999)) (lf 3288702993) (lf 8191327264458147414166) (lf 16980582645)) (node (lf 118207768879239) (lf 12819325083) (lf 16980353229) (lf 69827176415294)) (node (lf 855771900466610318) (lf 7047012421) (lf 61029808136231) (lf 3227943))) (node (node (node (lf 4764917767) (lf 98966247473176) (lf 4764917767) (lf 4764917767)) (lf 1532079) (lf 1080987069898670284) (lf 62129856946257)) (node (lf 5570207763) (lf 1466419) (lf 1008925627905638552) (lf 2039929)) (node (lf 101715094462601) (lf 16980091067) (lf 123710025162959) (lf 141304359002337)) (node (lf 15100813465) (lf 1794253) (lf 7584161895) (lf 3277119))) (node (node (node (lf 1677795333) (lf 138549740404776) (lf 1677795333) (lf 1677795333)) (lf 15906218149) (lf 981902380739747986) (lf 141303419314385)) (node (lf 46730922074117) (lf 270245118056103956) (lf 14967070875) (lf 13946306041455445753914)) (node (lf 1269907) (lf 4094042145) (lf 53332690051105) (lf 3219847)) (node (lf 99517413499013) (lf 14832738501) (lf 16712081641) (lf 3342667))) (node (node (node (lf 756688309476966532) (lf 2031736) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879702671) (lf 9003002017000365523092) (lf 2023669)) (node (lf 117108257235077) (lf 136901614280857) (lf 12839492374438441812044) (lf 141304224768221)) (node (lf 14832377997) (lf 5839118407) (lf 9445746396616225063072) (lf 3293463)) (node (lf 127005338427527) (lf 4058707078566841466894) (lf 132507057627309) (lf 3228003))))) (node (node (node (node (node (lf 141838207991812) (lf 3195245) (lf 141838207991812) (lf 141838207991812)) (lf 1384489) (lf 14966972615) (lf 1135039063399170220)) (node (node (lf 13758505101) (lf 126458065109076) (lf 13758505101) (lf 13758505101)) (lf 12819226767) (lf 52232641372183) (lf 2056439)) (node (lf 117110136283269) (lf 136351858360472) (lf 14832853205) (lf 9445872513900345131228)) (node (lf 990895282853200020) (lf 56630687948871) (lf 15906709669) (lf 3293467))) (node (node (node (lf 11074117765) (lf 98965710602256) (lf 11074117765) (lf 11074117765)) (lf 6789194545579406164104) (lf 6510223377) (lf 140203907735759)) (node (node (lf 1187857) (lf 131956831289446) (lf 1187857) (lf 1187857)) (lf 7583703057) (lf 123709622509781) (lf 16980549845)) (node (lf 18143619768341) (lf 1548349) (lf 53332690001999) (lf 141304358887647)) (node (lf 999903581216882830) (lf 7046995977) (lf 128108608413863) (lf 3244331))) (node (node (node (lf 11208351879) (lf 126454038577176) (lf 11208351879) (lf 11208351879)) (lf 3288702989) (lf 5839167571) (lf 508967238281003056)) (node (lf 10403111059) (lf 12148170899) (lf 6376104027) (lf 9445854497302812360888)) (node (lf 119307280490633) (lf 1135011022429913260) (lf 17114603743) (lf 141304224751841)) (node (lf 123705863905425) (lf 6241787981) (lf 8121098345) (lf 3227973))) (node (node (node (lf 2751668233) (lf 123157382692916) (lf 2751668233) (lf 2751668233)) (lf 1433647) (lf 46734747664404) (lf 8892402629997261095088)) (node (lf 10182981059645083369476) (lf 103916265447589) (lf 53332555817045) (lf 17114816699)) (node (lf 14698373275) (lf 4026925088) (lf 53332488618016) (lf 3318163)) (node (lf 1368103) (lf 8707854109071898083468) (lf 1941613) (lf 3195229)))) (node (node (node (node (lf 9798992004) (lf 3342701) (lf 9798992004) (lf 9798992004)) (lf 468400752277372964) (lf 14966972559) (lf 62129856897071)) (node (node (lf 918828891648401540) (lf 139652204838996) (lf 918828891648401540) (lf 918828891648401540)) (lf 1450033) (lf 51682885550102) (lf 2056419)) (node (lf 47830433718279) (lf 4228341811) (lf 15101305045) (lf 9335178535360133824700)) (node (lf 10805797015) (lf 118211393151111) (lf 1099008067021586596) (lf 3195173))) (node (node (node (lf 13221798021) (lf 123154966773776) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034123400) (lf 132506252353743) (lf 140203773452463)) (node (node (lf 7674638247921714299016) (lf 136355548954736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849681) (lf 123709622509721) (lf 16443416757)) (node (lf 13745371906056) (lf 4094074925) (lf 69825364418639) (lf 9445881521099734106302)) (node (lf 6509830169) (lf 57179973926920) (lf 9076870068535266394278) (lf 3178801))) (node (node (node (lf 13356032135) (lf 139648178307096) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 5839151123) (lf 141303419363565)) (node (lf 14161240211) (lf 33538661834789) (lf 8255168603) (lf 9445854496202495295672)) (node (lf 6789122479188201341064) (lf 1432213954964701230) (lf 140202699579599) (lf 1157564759124410592)) (node (lf 1315075283132653572) (lf 7315628109) (lf 13282196226605860044840) (lf 3293511))) (node (node (node (lf 92919001325703) (lf 138550545711156) (lf 92919001325703) (lf 92919001325703)) (lf 4228243495) (lf 117112149942421) (lf 1007715)) (node (lf 12147925139) (lf 9002857885867424759972) (lf 68725987057749) (lf 68727731888189)) (node (lf 12684845205) (lf 1459212463857246212) (lf 141302345441489) (lf 3326217)) (node (lf 56628003266567) (lf 7449747535) (lf 1639371844329504812) (lf 3211615)))) (node (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (lf 97318121824421) (lf 6510223439) (lf 69826438291535)) (node (node (lf 113809185431687) (lf 136353804124246) (lf 113809185431687) (lf 113809185431687)) (lf 7583703087) (lf 122609976631495) (lf 1859763)) (node (lf 118207768879251) (lf 12685107355) (lf 139103053717709) (lf 69826438225983)) (node (lf 12819062927) (lf 117661570228358) (lf 1099008067021340836) (lf 3326245))) (node (node (node (lf 2617319431) (lf 138548129792016) (lf 2617319431) (lf 2617319431)) (lf 163831125229612) (lf 123709085556881) (lf 1144046262788145326)) (node (node (lf 1204243) (lf 139654620758136) (lf 1204243) (lf 1204243)) (lf 132503030800529) (lf 136903762026649) (lf 17114783975)) (node (lf 88520954929289) (lf 11658900734477227950124) (lf 123710025195735) (lf 9408965512754617893054)) (node (lf 1319057) (lf 745551) (lf 9076870067985174806694) (lf 3309875))) (node (node (node (lf 1677795335) (lf 123156577386536) (lf 1677795335) (lf 1677795335)) (lf 15906250925) (lf 14698602707) (lf 141303419363505)) (node (lf 46730922074131) (lf 32988906012708) (lf 16846135515) (lf 8389615675)) (node (lf 7969822190145161560200) (lf 4228358193) (lf 9371954918371161194702) (lf 3162371)) (node (lf 99517145063557) (lf 14832771277) (lf 136905372803303) (lf 3244363))) (node (node (node (lf 92919001391241) (lf 1835104) (lf 92919001391241) (lf 92919001391241)) (lf 4058562945784431820814) (lf 8117540287063797563540) (lf 811059)) (node (lf 12147957909) (lf 9002857885867424645268) (lf 12839492374438441861204) (lf 68727664771132)) (node (lf 14832607387) (lf 14295801989) (lf 9445746397716005191840) (lf 3211543)) (node (lf 96218610196615) (lf 7449862223) (lf 16175177901) (lf 3342687)))) (node (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (lf 128105521160359) (lf 7583965261) (lf 13503584176538181550126)) (node (node (lf 11745222791) (lf 131956428636256) (lf 11745222791) (lf 11745222791)) (lf 7583703085) (lf 9076798002144061571222) (lf 2040053)) (node (lf 14429642899) (lf 16845889723) (lf 9298167940976811344076) (lf 69826371108926)) (node (lf 999887088542466190) (lf 4765294601) (lf 495453140528414790) (lf 3309863))) (node (node (node (lf 4765048839) (lf 1245208) (lf 4765048839) (lf 4765048839)) (lf 12483674284) (lf 1080978823360118928) (lf 62129856946225)) (node (lf 1812127763) (lf 3959857203) (lf 1117012018962530456) (lf 141303956283577)) (node (lf 119307280507017) (lf 12685058221) (lf 140202833862871) (lf 141304358969585)) (node (lf 15100813457) (lf 1794255) (lf 62129454243881) (lf 3309887))) (node (node (node (lf 2751537157) (lf 139649252048936) (lf 2751537157) (lf 2751537157)) (lf 12684992653) (lf 1744981) (lf 141303419314353)) (node (lf 46732801155093) (lf 32988905898004) (lf 14698569883) (lf 17114833147)) (node (lf 1532059) (lf 34088887386144) (lf 53332689952801) (lf 3227907)) (node (lf 12148121765) (lf 15906480325) (lf 16175145129) (lf 3178833))) (node (node (node (lf 9731940485) (lf 2064508) (lf 9731940485) (lf 9731940485)) (lf 16040468655) (lf 9003002018649834291348) (lf 2056437)) (node (lf 117110136316053) (lf 136901614182553) (lf 123709890978005) (lf 141304224768189)) (node (lf 12684796045) (lf 6912860231) (lf 1859683) (lf 3326231)) (node (lf 95668787273862) (lf 14027448519) (lf 16980484301) (lf 3309923))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x122245dc3810911 0x21ea45ec3870a4e 0x1c3a45fc8790b76 0x1a1417b48c18a36) (w 0x77419f82ed85da 0x75c17642f78202 0x1b4c38e48c38202 0x231e223848a918b)) (q (w 0x232612c825b0305 0x232e379867108c5 0x23a466c6710e39 0x19fc386408f87c2) (w 0x37c16c470d8e22 0x1ae42a7849a8e23 0x23461c0848e919f 0x234e1f083dd0315))) (q (q (w 0x16462c886810b2d 0x16ba2cbc28b0149 0x1c6a46ac68d0d2e 0x76417a48d78c16) (w 0x1cb246cc69908de 0x1c1a46dc68b0d22 0x237635386e10be6 0xf0246fc0630261)) (q (w 0x238e2a288e18a76 0x3a472c6790915 0x11e401688e781e2 0x1a0c23b48e988ea) (w 0x1a4423c447788fe 0x23ae353870708ff 0x1a9c476c6df0e0d 0x23c6223846491df)))) (q (q (q (w 0x46c479c6b9093d 0x3ac07d800e91eb 0x23e608c800e91ef 0x1a2c25148fb822a) (w 0x1ce4476449d893a 0x21bc43884a38d3a 0x1aa445a48ed90da 0x1a1c38348fd8d46)) (q (w 0x24060de815491ff 0x1b32481c0ff08f1 0x1f52366c6cf0cfa 0x205440546cf903e) (w 0x241636f870a9017 0x1b12483c69d0d89 0xd4c11f49098d42 0x243639c86c49217))) (q (q (w 0x1b22487c5bb0c95 0x150424f49118d3a 0x245633887189227 0x1b7c38449178912) (w 0x240e35789029233 0x1e0a48dc73d1209 0x24763f78783903e 0x67248fc7770221)) (q (w 0x1a341784921836a 0x24960da819e9247 0x249e27285e70e1d 0x24a6351869d10dd) (w 0x1df2495c5f30e19 0x1a4c38447678ece 0x1a9c445477d8d0a 0x1a9c431492d8d3a))))) (q (q (q (q (w 0x1fd43ed492f8d52 0x24c611b83b90f56 0xbc2499c6b50d91 0x3cc0074935858e) (w 0xfd41fd8916926f 0x8dc3b587ac87eb 0x1eb6228847887f7 0x245e1a186a90e15)) (q (w 0x23d249cc34906c9 0x6d40a848f58aa6 0x1de640d87789277 0x24f628d86a708f1) (w 0x24fe28385190781 0x21844a0c2f910a5 0x1dfe3b5877e9287 0x94c11f49458222))) (q (q (w 0x252617f887c928f 0x119a4a5c5f90e19 0x1ce4363494d888e 0x13bc426494f8d62) (w 0x254e17d86c692a3 0x1c724aac5410939 0x1b8427149578db2 0x256e2f9866492b3)) (q (w 0x119a4aec5090781 0x1eac11b495f8cf2 0x258635886c88f57 0x8ba4b1c60b0e3d) (w 0x145448b496583f6 0x13541ee83c092cf 0x116c0b284e292d3 0x25ae159866c88b7)))) (q (q (q (w 0x23a24b6c23d0595 0x41c49b48e9927e 0x3f4076800e926f 0x25be151836481db) (w 0x1bda4b8c5e70b1d 0xddc23d497389ca 0x11ec4b4847892eb 0x1baa4bbc0ed12d3)) (q (w 0x1c8e11e84db0e46 0x47c007810712e9 0x25dc24f497588a2 0x1a4439b497788a2) (w 0x1bda4bcc55311ea 0xf642c6497b8da6 0x25fe21e897d87aa 0x20fc4c0c2fd10c1))) (q (q (w 0xb2c37e869a9307 0x25dc09a811708f2 0x1a7c36546fd88a2 0x261e074800e930b) (w 0xcc44bd498981ea 0x263607a81569317 0x155a4c7c3df0c0d 0x67420384dd89ba)) (q (w 0x1ba434d4557834a 0x264e33c82d89323 0x20424cac3310ded 0x186c4cbc3b90d9e) (w 0x266e29484889333 0xe5c474c45111d1 0xda41d4499d809e 0x26860d88564933f)))))) (q (q (q (q (q (w 0x208a4d1c6df0e59 0x206c3af49a580ca 0x26a600387a7134f 0x1f4c3ac87c506dd) (w 0x97430349ab8772 0x8c24d6c58d0b26 0x26be303825704ba 0x8fa4d8c6eb0d35)) (q (w 0x179c32649b38682 0x26ce19d89b2936b 0xee400389a70fad 0x26de2f386f4934f) (w 0x1c3ad875d123d 0x247e19886f48ebb 0x1f5a4dcc3771359 0x111c4cd49bb9036))) (q (q (w 0x26fe1b48462937b 0x138a4e0c16109c5 0x163a4e1c1610a12 0x1b8c34d49c58bfe) (w 0x3c11f89c78592 0x16342c7837503aa 0xd1411f49c98bfe 0x14744ae49cb867a)) (q (w 0x67c18e835492bb 0x1dac3b44355834a 0x1dae16380d08ed3 0x164c12b865b131d) (w 0xbec0ec858f0462 0x263e06984688cb7 0x1bca4b8c9710de5 0x1bca4e6c69b0da2)))) (q (q (q (w 0x13c0ff49cf8bce 0x274e171830093a3 0x3c49ac0ef1269 0x1b4c37949d59186) (w 0x2766212856093af 0x8fa4edc6e10d35 0x1b8437183c10c0a 0x25744e5870d0e16)) (q (w 0x277625e86c48c0b 0x1b1a4efc5ff0781 0x10942b249e19306 0x2796151836693c7) (w 0x1cb24f3c28f06cd 0x6bc2b149e98aa6 0x27b6203839693d7 0x124c4f7c69f0d89))) (q (q (w 0x169c02786b313da 0x27ce212856693e3 0xf024fac4ef12e1 0x19ac33283ff0bfa) (w 0x7fc10c89f493ef 0x19fc36882810d8e 0x1acc4f8872d0e6a 0x16a42d585a7009e)) (q (w 0x19ac12b866293e3 0x27e634f86c693eb 0x1b3433f84930e59 0x19fc36249fb8d8e) (w 0x27f639a872f0926 0x27fe35084a90d89 0xcc4500c1af06c5 0xbec4ff88631407))))) (q (q (q (q (w 0x27f41a4828103fe 0xd8a502c04f13f6 0x6bc4328a078662 0xd2414081ff05f6) (w 0x1b1c1cb84070e6a 0x13c50288830d42 0x281e5038860940b 0xa040ff82fb035e)) (q (w 0xe5c20387350692 0x1b1c5028481009e 0x281635985a70b56 0x281650286a110e5) (w 0x7fa504c9ed0e59 0x1cd2505c2790436 0x27c45024a0d93da 0x1b9c11f49f1907e))) (q (q (w 0x283e1988366940b 0x28462e582a30425 0x10941d74a1380ce 0x285e0338a158b96) (w 0x286e4298a1986f6 0xe5c1ff866b10f5 0x7fc13c8a1b143b 0x17ac37a4a1b809e)) (q (w 0x169c2d58a1a943f 0x288e2e582129443 0x14a4512c1af13c5 0x2874514c881144f) (w 0x13c43a8a210436 0x21ca510c5a70b56 0x1acc5108a2b93fe 0x28864f8883f0b4e)))) (q (q (q (w 0x1592516c10b0261 0x1acc4fc4a2f8856 0x254a510ca210b4e 0x1b4c4b849538d46) (w 0x16a436382191102 0x28c635985a709de 0x1d7e3b0875f000d 0x25c23b0c69f1461)) (q (w 0xb7c33981c90d3e 0x25c6277833105b2 0xda4518c69f0b19 0x16a42d389709467) (w 0x25c6510883f01be 0x34251ac67908c9 0x1a6c00786eb09c2 0x8f417182eb03c6))) (q (q (w 0x1bb40ff830109c3 0x4ca51bc69f0d8e 0x28dc2c74a39835e 0x28de36986f30bce) (w 0x164c2f383691195 0x7fc2708a3b8b1e 0x13bc3768a3710e2 0x28de0af81a089c3)) (q (w 0x12f4248849509c1 0x16a42ac86b30d8a 0x28843b0897108be 0x1a7c02785a713e2) (w 0x12562d386b313f2 0x1a6c06580cf034d 0xf541bc40cb8dd6 0x163c333802f09c3))))))) (q (q (q (q (q (q (w 0x25c622b89908ec3 0x20624c8c02f03c9 0xf3437949f187f6 0x1d6440285ee9443) (w 0x28c251ec3b90fa6 0x7fa3b0c69f0ec2 0x163c3b08279042e 0x169c02786f30bce)) (q (w 0x117c36985a90b56 0x1c4c376875109de 0x1a6a10bc69f0ab2 0xb1c007431f863e) (w 0x28fe17888c30ec3 0x1252520c1f9047d 0x26a411b4217842e 0x290e03383ae9353))) (q (q (w 0x1d8617881e30ec1 0xf7c1bc4a4585da 0x164c524c025148f 0x1a8c0ec865b0b1e) (w 0x1bac11e81fe9497 0x116416383bd0d36 0x163c017800f06f2 0xef634f804f1462)) (q (w 0x284441982a10419 0x27cc42d420d80ce 0x9e405781af041a 0x1b9c39f823f0506) (w 0xf541f0869b077a 0xde403e8459058e 0x7240ec81df001e 0x79c518858f005e)))) (q (q (q (w 0x27321dec69f009e 0x78c0078459058e 0x27362f3869f009e 0x20e4526c4270acd) (w 0x1cfc32c80af035e 0x8e414182790c0e 0xde4012802903fe 0x292c4e6859307be)) (q (w 0x1a7c376804f077a 0x19c508886a877b 0x273633982d88cb3 0x293e4ca833101be) (w 0x293a528c2c90d35 0x27cc4354a5389de 0x294c43881af0e7e 0x1acc10b83bd09de))) (q (q (w 0x117c41f85a90b4e 0xea210bc49509de 0x1e9c11b43bd884a 0x295603383ac8f4f) (w 0x8fa3ebc7d70771 0x28fc52bc33f0672 0x19c437b4a5985f6 0x22c252ec46314b7)) (q (w 0x22ca52fc7390e7e 0x297e52f88b90e8a 0x298648b869305e9 0x15344e04a638686) (w 0x180c2c74a658dca 0x1b9c10c83c1047e 0xa0439681ff0dca 0x1b1436389fd0926))))) (q (q (q (q (w 0x271a533c69f009e 0x754007823f08b2 0xbc1bc49c783b6 0xb9c12c81e494d3) (w 0xbc1bc83dd0e1a 0x8644e94a6b9462 0x86422f8a6a93a7 0x1b844e9869a94d7)) (q (w 0x1b1c53585ff0782 0x1acc36284910d3a 0x1a741c685a90b4e 0x29ae06f813293a7) (w 0x21ea32cc0670cb2 0x1d1410c88531426 0x29b641f81e713a6 0xd9203ec02300f9))) (q (q (w 0x284c4294a6f854e 0xbc2538c83f03ce 0x25b434d4a7384b2 0x28c40f186fb03fe) (w 0x1a74359800b005e 0x1bfc07782f092db 0x3c32c82c70d36 0x29c442d81af12da)) (q (w 0x20fc2d4804f03ce 0x1b2c24889d30e8a 0x1a742d386b314da 0x1acc34e89c68923) (w 0x12440fc85a9009e 0x196606f82da8923 0x8fa066c0cd0595 0x1804271869b0642)))) (q (q (q (w 0x163c1e087010df6 0x27141e0496d9392 0x169c027896d08ae 0x25b60fc838d0b52) (w 0x27144e3c54b0781 0x1a741c685a912da 0x181435985a70922 0x25b634e838d03f2)) (q (w 0x1c3a4e4c07f0319 0x25b453849d38c02 0x29c6300858e94db 0x21ea53ac36908cd) (w 0x1acc3638a778e8a 0x25745314a798d3a 0xc040d7813301a6 0x256c34e885b00ce))) (q (q (w 0x9e41c685ab0d86 0x29b453c804f03fe 0x169c41f849112da 0x256e339871c8923) (w 0x1acc2488a770d89 0x1246536869d0b4e 0x7fa4b6c4ed08c5 0x1d5c0034a4b9496)) (q (w 0xbec4ea47578eb2 0x85c248887e8eb3 0x124653a8592842f 0x275627780df11e1) (w 0x179c4dfc9bf1461 0x14842b14a6389de 0x1d640ff82810e6e 0x1be437983270da2)))))) (q (q (q (q (q (w 0x13c359886114c6 0x13bc2d485ab0b4e 0x158a3acc1af088e 0x1a7c3ac4a6389de) (w 0x111c1bd899b1102 0x85c43f887513aa 0x29640ff4759907e 0x179c33889be93ab)) (q (w 0x22024dfc6f90dee 0x111c4cd8a598e72 0x5841e04a6d86f6 0x1d64536887494eb) (w 0x1b7c3974a6d842e 0x1a7453689dc94f3 0x1acc22f82170eb2 0x225210bc5a70ab2))) (q (q (w 0xe3433588551426 0x28ac1cb475987fe 0x16ac02781e70eb2 0x20fc2d386b3042e) (w 0x284e2408a1a93bb 0x16ac13c81f913ba 0x27c24eec5a7107e 0x1c7413a861b0696)) (q (w 0x36c0994a1b8e32 0x13c4ee81fe9457 0x19ac1ff839694db 0x28762408a1c94f7) (w 0xe5c20389a31451 0x29b410d8a1d0902 0x1b1c41f85ab009e 0x287634e85a70d66)))) (q (q (q (w 0x156425e838d0c09 0x169c35986c513ba 0x12a443a46058d3a 0x1acc3628a1d0c0a) (w 0x21ca302c69d0b4e 0x14a443a4217842e 0x287628283c093bb 0x28a623d847907ba)) (q (w 0x11d4536c5171439 0x28a4061800f005a 0xe342548451093e 0x277434e804f0d66) (w 0x278c43d49dd8a42 0x1d1453ec1af1453 0x20fc302821713ba 0x2676254899c93bb))) (q (q (w 0x181630289dd14b1 0x7e417d89b3147d 0x7e44ea49dd8d3a 0x275602789370d46) (w 0x123a51fc1e3001d 0x27544294a7f8a52 0x2a0e1c688e89503 0x3c542c3770b25)) (q (w 0x5ac0d34a87858e 0x6bc098810b0aae 0x19c50c887b0e7e 0xe5c203887f092a) (w 0x1564302883f009e 0x5ae14082831502 0x5ac1c684a911d1 0x127a0b5c6a3009e))))) (q (q (q (q (w 0x12a4228896912ea 0x24dc35186b3071a 0x284c3ac4969809e 0x16ac2d381e70d86) (w 0x1d6641f804f072e 0xbd44bac02f001d 0x11e423b869908aa 0x25d423e4a13926e)) (q (w 0xbc41768699058e 0x24dc3518a130eb2 0x5ac13c89d5009e 0x1a8c522497592d2) (w 0xb8e1718a869427 0x834059817d015d 0x115423d858b0cce 0x72403e81e3001e))) (q (q (w 0x284c3ac82e305ea 0x16ac2d381e712ea 0x24dc351883f0b52 0x9e41418a8113aa) (w 0x25a41cb83ff02d6 0x13c4ea81ff009e 0xcc44db407d842e 0x1a8402788e882d7)) (q (w 0x5f610b838d0952 0x61a106c04f072d 0x33434d42e382ba 0x101c0d3815f0dd6) (w 0xd2410683bf0816 0x123c46284450216 0x21fc43a85291336 0x1acc1bd871302fa)))) (q (q (q (w 0x1a8403e86050b52 0x26e4007417d842e 0xd8a0d3c1a702ba 0xa9c1b347598692) (w 0x6dc4b4c82911d3 0x69c09180c70346 0x21fc19881af0eb2 0x21405840c790f6)) (q (w 0xb6433986f68247 0xe3420380c6834f 0x169c02783bb0816 0x20743c040c78b52) (w 0x31c4ce820c8eb3 0x181441f88810e7e 0x31e0be82170d42 0x15920bec2b50161))) (q (q (w 0xddc23e420d884e 0x1e061bb8476842f 0x25d642a852910bd 0x158a4cec44d1335) (w 0x57406849b98a52 0x28661a8873693ab 0x1f603e80c710c1 0x181403e849510fd)) (q (w 0x12dc4c186ca80fb 0x1f409285a70d66 0x21c21e40c79252 0x12560e080ab0166) (w 0x21c2302c98100f9 0x219439c84471336 0x31c1bd886310de 0x1acc30286cb0962)))))))) (q (q (q (q (q (q (q (w 0x291603e89290b4e 0x2ca540c9bd10e5 0x19441c8a878376 0x297c42f8a1100a6) (w 0x2a1c4164a899502 0x2254508805300ca 0x1d142588a8910aa 0x27740ff82790e72)) (q (w 0x102c1ff837b03ce 0x1acc36584b1072e 0x1f402788f70b4e 0x24a43028a4510fe) (w 0x169c35989e1018e 0x31e494807d024a 0x2b2494c0cf08b9 0x117434d49dd80e2))) (q (q (w 0x29160328a1093c3 0x2a2642a8895105a 0x2a2e25b86a10d95 0x2714546c9910b19) (w 0xde42c94a8f8bfe 0x1a6c165800b03ca 0x2a4654783c10dc2 0x2a3c54884570781)) (q (w 0x7fc11c823d0dfa 0xe3436586c505fe 0x169c02786b30962 0x31c166807d0b52) (w 0x21d41bd8a80818f 0x169c35982ff1516 0x20a237ec0c700fa 0x28440298065150e)))) (q (q (q (w 0x102c1ff887b1503 0x2a463a2866a951f 0x7fc4298279151e 0x16ac2d381e70dfa) (w 0x31c1cb83ff00fa 0x146c23c46fd809e 0x22cc5228838951f 0x53442f8a910166)) (q (w 0x1b1417f8a0b0296 0x1bf452c86c71346 0xe5c20383ff0816 0x13c35981e7018e) (w 0x31e03e85ab0b4e 0x61a37eca2f1051 0x31c43f4a4582c2 0x6d40a940c78d3e))) (q (q (w 0x24a6494869a9523 0x67c18e80cd0dd6 0x12c443a4a938aae 0x2a5e0da81a4952b) (w 0xbfc0ff82830502 0x13c54a86cb1533 0x1a6c0668920952b 0xa0454a84970e46)) (q (w 0xbfc0ff823d0506 0x1bb402784b10d96 0x27b454a4a9b859a 0x1acc4de804f1536) (w 0x1f42d485a706f6 0x2a4a54ac0c70d3e 0xefc2058a93836a 0x2a2c36584b1072e))))) (q (q (q (q (w 0x2a641668559009e 0x25dc4394a99809e 0x101c02783970962 0x16a42d386b31532) (w 0x31c34f86ed00fa 0x114424f4977952a 0x2a6616589b0952b 0x21d4085837b14fd)) (q (w 0x1f402784b71506 0x2782541c9770d3e 0x68c16581610dd6 0xa0c140811b022a) (w 0xbfc09c81ff047a 0x1a6a375c2cd0dda 0xc7a191c3230642 0x2a6419181a30636))) (q (q (w 0xefc205811508ba 0x1b2c258813b072e 0x13c3598a830dd6 0x1bb403e85a90b4e) (w 0x25dc34f82cd018e 0x13c24c89ec8277 0x1bd209dc9770276 0x123218fc5eb066a)) (q (w 0x226c2ab84998216 0x1c8c34d46eb86f6 0x6740d280cd092e 0xe5a24bc23d0236) (w 0x4542228a99077e 0x13c24b85570dd6 0x8f416685590b52 0x7fc0da82810506)))) (q (q (q (w 0x1f402786b305fe 0x4ec34f80c70dda 0x12340858a928dd7 0x111c16686ed06f6) (w 0x1564391c88f1136 0x42c029814e92ef 0x101c205897693c3 0x1b2c2588397077e)) (q (w 0x1a7c09d86eb1516 0x16a42d3804f0d66 0x1fba09dc0c700fa 0x14d4367c3b90d9e) (w 0x1bae03f89dc8a6b 0x25de2778331137d 0x286218bc317068d 0x1d400749bf8dce))) (q (q (w 0x29614180a493db 0x3c47d815d033d 0x101c1ff840b0dd6 0x169c2d489769433) (w 0x6ec50c4977818e 0xd9a50cc04f072e 0x13bc2b34a838542 0x2a6654588729527)) (q (w 0x2a6e03e85a70d66 0xa0c1cb83ff1501 0x282c43d81ff10a6 0x13c0f38a9b05fe) (w 0x25dc09d873f00fa 0x7fc140897892ef 0x12c434f86cb05fe 0x1acc09d8977009e)))))) (q (q (q (q (q (w 0x4ee03e85ab0b4e 0x25de17e86a30d95 0xa0c14081b5092d 0x13c17f86bf03fe) (w 0x12c44bb89850dda 0x1f42d485a70d66 0x6c42b34497818e 0x25e6277842b0d7f)) (q (w 0x209a302c13b0c09 0x2a2c4318a1912f2 0x26f4438873f10d6 0x2a2c43180c706f6) (w 0x1acc2d3807d0c0a 0x4ee09d849710ca 0x2a62432c1e305e5 0x1f435985a70c0a))) (q (q (w 0x28662f386f892f3 0x1a4c39b87510cce 0xbca540c3270dda 0x28fe35188f7147e) (w 0xde44d6873f0195 0xa045408a3f0016 0x2a2c2d4823d04f2 0x13bc20583bf0d46)) (q (w 0x101c1ff8a1312f2 0x23dc24b83970776 0x1bb4302813b00fa 0x13c2d385ab0ab2) (w 0x4ec52580c70d66 0x13c35986051516 0x1bb403e85a90b4e 0xbfc4fc40cb818e)))) (q (q (q (w 0x169c02786b303fe 0x242209dc0cb00fa 0x29a42c74497896e 0xeec303869f135a) (w 0x29ec24086ed072e 0x181624b804f0902 0x181444184b113dd 0x27f45064605892e)) (q (w 0x2cc4de8a8891ef 0x27e4258814b029a 0x12c41cb83ff0cd6 0x79c4f7837b0d66) (w 0x7e402786050506 0x32c09d823904f2 0x169c2d485ab00fa 0x21c2302c0c70d66))) (q (q (w 0x1a7c36382fd0e46 0x12c41cb83bf080e 0x125c47b860513de 0x32c09d82830502) (w 0x1acc2ac807d018e 0x16ac2d485a7009e 0x229425c89ee80fb 0x27ec33f8a08818f)) (q (w 0xbfc0ff40cb8d8e 0x31c47b82810196 0xa0447b40c7809e 0x209a065c04f03fe) (w 0x15e405984e5132a 0x4ee50381a90356 0x125e27281a90af1 0x1cd41a4813b107d))))) (q (q (q (q (w 0xe5c20383ff0816 0x1b4436f887f10ee 0x254c10e8a09009e 0x169c03e8a0b0196) (w 0x32e02785ab0d66 0x1acc065838d14cd 0x27e42d585a90b4e 0x31c44085a70d66)) (q (w 0x1acc2d385ab00fa 0x32e0e482de818f 0x6940d0840b14e9 0x19c511413b91c6) (w 0x169e1b48476843b 0x84a2d4c3ff0ae9 0x10a4326460580ce 0x23de228847a8e47))) (q (q (w 0x31c440874110ed 0x12a436540c780fa 0xe3425e49798d42 0x27ee33a859e932b) (w 0x12b449949fd891a 0x281e34b85949267 0x1c24349825305dd 0x10a41d74a0984ae)) (q (w 0x284e05181a2941b 0x1c62511c0990165 0x12cc3644a3f8c16 0x1d2c3634a4b8d42) (w 0x29d635985d714cf 0x1acc2e985830b65 0x2a06042818c94f7 0x126a544c62f047d)))) (q (q (q (w 0x14dc24d4a8b8a7a 0x174c3634a9988ae 0x2a762a387309537 0x18da54dc6b31535) (w 0x96c0c64a9f8812 0x185c30c89309543 0x2a9633a85a29547 0x3ec0ab802305e5)) (q (w 0x2aa6337859e954f 0x15ea555c6d30e31 0x14f42bd4aad8a82 0x162423d4aaf885e) (w 0x2ac61bd85b68b13 0x860aa802102a5 0x2612559c4e508ed 0xbb255ac6b30ba6))) (q (q (w 0x10a41d84ab781ee 0xc960af83249573 0x61a54ac4a71529 0x179c2ca4abb82be) (w 0x2afe2f98708957b 0x2b06444860b110d 0x251a561c3811129 0x1142d9494784f6)) (q (w 0x2b1e04f81a4958b 0x2aaa564c0ff08f5 0x16dc2f24acb8c16 0x1a0434b82ee959b) (w 0x1a0434b82f2959f 0x1abc2288ac895a3 0x1da63b480069593 0x16ca569c53f0939))))))) (q (q (q (q (q (q (w 0x2b562c185d10d76 0x219256bc0650761 0xe0424648658d5a 0x2b6e2ee86cc95b3) (w 0x69256ec3810b49 0x182c3254adf8132 0x29cc1794ae18852 0x23ce29f88f294e7)) (q (w 0x1cda571c60b0c8d 0x10ec05a4ae58c12 0xae612982b895cf 0x2ba602180470155) (w 0x11e2575c5dd0d8d 0x160c2d64aed8a1a 0x2bc6012847a95df 0x2812579c6d30e35))) (q (q (w 0x2bd639a87310c52 0x26ee1dc89bb0f8d 0x2bd257bc5f311d5 0x1adc31089bf1216) (w 0x2bee347859495f3 0xd443984afd8e0e 0x1cd257fca05047e 0x165a399c7330d0e)) (q (w 0xa404745978822 0x11e02380a4811f 0x332052c6b513fd 0x1ad44bc40cd8642) (w 0x1cd62558ac88643 0x29c24bcc6a51389 0x70437549c58d4a 0x27fe3558a848dd7)))) (q (q (q (w 0x2822538c6a515f9 0x6e409d4a098682 0xfd629783f48277 0x2b8232dc6a30cb5) (w 0x1d940034a858b7a 0x1d6e3ad80068ecb 0x8da003c763000d 0x1e9411b47638f46)) (q (w 0x8de3d482368f47 0xb0a3d2c7b50585 0x1edc16147a98f66 0x1ece3e983b88587) (w 0xee23dac7d50771 0x1f6c1dc47b78fb2 0xee63ee83b88fa7 0x16023eac7fd0b01))) (q (q (w 0x1fec2c047d99002 0x1f763ff85808fb7 0x1b722c0c7f90b01 0x20743cc46dd9042) (w 0x1d8e40e87628f33 0x16023d9c81d0f65 0x207c3c74581903a 0x1f9e40f87e68f1f)) (q (w 0x1d6a3fcc81f100d 0x207c3d1475b903e 0x1ea640f87a88f47 0x1f6a3dac81f0f69) (w 0x206c3c847db903e 0x1e7640d879c8f23 0x1f323e3c81b0f8d 0x206c3ea47cd9036))))) (q (q (q (q (w 0x1e4e40a87928fab 0x8da003c815000d 0x20543db4237902a 0x1e1e3fa87868f6f) (w 0x1f223c4c7f50f11 0x1fd43e747c98fea 0x1f8e3fa87e28f9f 0x1fca3f5c7f50fd5)) (q (w 0x1fd43b247f38fea 0x1f4e3fa87d28ecb 0x1e5a3e0c7c30f81 0x1f0c3d047978f86) (w 0x1dbe3e1876e8f43 0x1e2a3bac7c30ee9 0x1aa4504478b8f86 0x1fd634188d88f87))) (q (q (w 0xb6a32dc5e10cb5 0xafc4d447fb8cee 0xb640e687fd8582 0x10d433147ff85be) (w 0x98438548018bea 0x20561c08868900f 0x113c40dc3830ebd 0x21a240ec48b091e)) (q (w 0x15ca40fc86b0c16 0x3a410c543085e 0x282648188d988aa 0x1c32391c5c70e45) (w 0xda423e4ac98a36 0x2bf60d789f295c3 0x2aa580c4150169 0x269a581c27b050e)))) (q (q (q (w 0xec2582c44b0892 0x257c16c4b07884a 0x2c2636f873092bf 0xee24abc52512ad) (w 0x56a20dc41b0842 0x249c32640bf817e 0xb1419249278ace 0x2c3638b85649617)) (q (w 0x1b842a584571385 0x116408f80d09387 0x2c3e077815d058e 0x1dea588c4e70771) (w 0x17c2589c113000e 0x158a58ac7d3101a 0x2c2258bc4e70a4a 0x2c6e35c8b198aa6))) (q (q (w 0xf0258ec6b91611 0x8dc3dc4b1f8a92 0x24c0d24337866e 0x2c8600387728f73) (w 0x146c591c10508f1 0x15444e34b258d52 0x2c9e2728464938f 0x2aa3dcc1210f71)) (q (w 0x159a594c093010a 0x19c0984b2b8842 0x2cbe36b86f6965b 0x3a598c6b90e6d) (w 0x1c6a599c11f0242 0x1c7a59ac26b04da 0x1f7a59bc26b04da 0x1cec4d147df8f66)))))) (q (q (q (q (q (w 0x2cee14289b29673 0x2cba59ec2450df1 0x2c840734b3f8656 0x2d0601e85a29643) (w 0x2d0e02d80dd0265 0x2d025a2c3f70b3d 0x18843354b418076 0x1fa406b84fa968f)) (q (w 0x2d263eb87b70ebe 0x2d2e1a586db0e39 0x11f2530c6a914c1 0x1cec58c4b4d88a2) (w 0xfbc38c4b198d72 0xd8a5a7c52b0aca 0x154c4404b518696 0x2d5620b83ae96a7))) (q (q (w 0x4ca590c0b91641 0x109c1d84b5780ce 0x2cf61248b3c96b3 0x1cc439b86210ea9) (w 0x1144082847c96b7 0xdec290849c96bb 0x2d86409861a96bf 0x268a5b1c6db0e35)) (q (w 0x17ec48c4b658c4e 0x2c25b3c6a90682 0x10cc0584b6982ea 0xf244654b6b8136) (w 0x206430d4b6d878a 0x2dc619989a896df 0x2d425b9c6d50ded 0xa643d54b518656)))) (q (q (q (w 0xd341b24b758522 0x2de63de834e96ef 0x12925bdc68f0e6d 0x2d2c4984b7d88a2) (w 0x2e06224846296ff 0xf025c1c6e30e1d 0x2740594b858dc2 0x2e1e1a488cc813b)) (q (w 0x1c225c4c07f0161 0xa2457f4b8b8dc6 0x2d9e5b38b1d1346 0x84a5c6c3690759) (w 0x1a3c2d641e983d2 0xd4c57a4b8f8e5a 0x14ac29287d29723 0x14ac29287d69727))) (q (q (w 0x2e5e1a18a60972b 0x2e6622884a908f1 0x1cda5cdc7391231 0xffc21e4b9d8812) (w 0x108e2118566973f 0x12925d0c69305e5 0x21fa5d1c10b06f6 0xccc1b34ba589de)) (q (w 0x16b414281fe974f 0x3cc23d4ba98b66 0x2eb614486349757 0x245a58ecb1d1346) (w 0x11640074baf89ca 0x2ece12980aa9763 0x281411f83510e5d 0x6325dac2b5055e))))) (q (q (q (q (w 0x145c4774bb7810e 0x2640584bb98bf2 0x1cba5dec2af1777 0x19aa5dfc62906a6) (w 0x1cfc3624bb5976a 0xfc42b24bc18d62 0x2d125e1c4170752 0x8141154b4586fe)) (q (w 0xfbc1f5859e978b 0xa7614e8366978f 0x16ba5e4c5490935 0x1c4c063c5ad018e) (w 0x10241cc4bcb8d62 0x1ad425886c8979b 0x2f460d6820c979f 0x24425e9c5f30e1d))) (q (q (w 0x1d044b049118e8e 0x2f56350847a92c3 0x12225ebc7490e0d 0x143423b4bd98a42) (w 0x2f76022839897b7 0x244e257811b1225 0x2b125efc5e70b21 0x17d42c84ac58086)) (q (w 0x12e434f896097c3 0x2f96355847a97c7 0x13c14285ab0405 0x16ae03881568407) (w 0x1b2a5f3c06b001d 0x2af25f4c6a50bba 0x101c1cc4beb86d2 0x1ad422c84a1093e)))) (q (q (q (w 0x2fbe038800e97db 0x1ac0dd811902a9 0x18341bf859e97e3 0x2fd62e0885897e7) (w 0x2fde0a9804102ad 0x164a5fcc11b02a5 0x21405a4bfb95a2 0x19f4344859297fb)) (q (w 0x2a9655288ba97ff 0x30062fb81df0b1d 0x1b1a601c5c710b5 0x162c23e4c058d66) (w 0x1a4c34c870f180f 0x161c3844c0985e2 0x302e07a800e8b0f 0x1f62d6807d0b5d))) (q (q (w 0x26f2606c5830b1d 0x1cfc5754c0f8702 0x304e22388ba9823 0x305607a8071029d) (w 0x305e2e985831461 0x3a60cc4510941 0x1d145754c1b81de 0x174c2c1807c95d7)) (q (w 0x37c2324c1d8d66 0x4340878768983f 0x1f5c1dc881d1843 0xfd61fa83fc9847) (w 0x2baa1fec61106fa 0x309634f85f311fe 0x2c22613c36908e9 0x1a745754c298d62))))))))) (q (q (q (q (q (q (q (q (w 0x30ae25387ac95d7 0x2832616c50d0e19 0x40460d4c2f80c6 0x13a429185629837) (w 0x30ce27889f29863 0x2cf61998b3d06cd 0x133626384cd08c9 0x19ea61ac5830d35)) (q (w 0xb423c4c378da6 0x30ee3508c3988ea 0x4b24c6c0751319 0x182460e4c3d835e) (w 0x31063148732987f 0x310e399828b0349 0x240a622c6ab08f1 0x281c17a4903896a))) (q (q (w 0x311e0df8574940f 0x1d24624c43b0af1 0x31360ec82ec9897 0x18843964c4f85f2) (w 0x12ac47a4c518d6e 0x14f42d448f588a2 0x314e35287068b53 0x315e36f8c558be6)) (q (w 0x316631385430e65 0xeb262dc4050349 0x1aec2504c5d8b9a 0x31862f9891898bf) (w 0x1cca631c5470e65 0x2302632c6270aaa 0x1e440e748c18d4e 0x31a63538aec98cf)))) (q (q (q (w 0x2a72635c5ff0e1d 0x1d1c35886df06a6 0x31be3a3896698db 0x1282638c5e10d99) (w 0x127a639c49f080e 0x63263ac6b50952 0xbf41784c778352 0x6ec03b814e98f3)) (q (w 0x30a639c8c2898f7 0x2bb263ec6b30d89 0x11ea63fc69d0966 0x199a640c47907ba) (w 0x153c63a4c838c4a 0x321e1508364990b 0x304263cc6a318f1 0x175c3624c118d3e))) (q (q (w 0x174c63e4c898d66 0x32362e986c49917 0x127a647c50b08ed 0x1272648c49b009a) (w 0x32560908c93871e 0x1ad422884a91921 0x326609084a4992f 0x1ad4256874b0d89)) (q (w 0x32762f9858e9937 0x3236359869f1919 0x15da64fc60303c9 0xb9c2c74ca18372) (w 0x1a2c2c286c49947 0x23ae63f88eb17b6 0x2eb63968bad0e61 0x1ac44f74c7f8d62))))) (q (q (q (q (w 0x329e1c784a4994b 0x12ac35380f9151d 0x1a446484a8f88a2 0x4640a74ca98d0e) (w 0x32b63058af29957 0x314a657c5470af1 0x15ca629c5f309ca 0x115423c4cb18a7e)) (q (w 0x2e2e2f98b8a9967 0x14f4649c11d1925 0x32de1318606996b 0x256265cc5830b25) (w 0x1a9455f4cbb8a6e 0x14e437284e2957f 0x10042018732997b 0x33063488706997f))) (q (q (w 0x1a9c1ea83d908ea 0x33162f086c49987 0x15d250fc333143d 0x192a663c5130372) (w 0x181a664c2a70852 0x140c2714ccb84c2 0x333e22b8c90999b 0x192a668c5db0d95)) (q (w 0x33563048cd38546 0xde4381802d05d9 0xc842c9858f12f2 0x335e34e82fb03b2) (w 0x336635080f91731 0x336e21c80870169 0x2afa66ec3431255 0x199266fc6df0686)))) (q (q (q (w 0x2d9a670c66d0806 0x14842b24b678e76 0x3396315866499c7 0x126a673c6270cd5) (w 0x13bc2314ce98732 0x3fc25587ac99d7 0x115c2a5849e8f5b 0x33be22b849e99db)) (q (w 0x25ba678c1c302a5 0x26d4387496f8692 0x33d60d8836699e7 0x24aa67bc4150af1) (w 0x1cec3834cf98e92 0x33ee35286df0be6 0x1b2267ec2710c39 0x11d267fc69d0e72))) (q (q (w 0x23ba680c50d0d4e 0x15d2681c50d0e7a 0x13943874d058a42 0x76407582f29a0f) (w 0x182453c4d098d5a 0x2d962a18b649a17 0x792686c79d03e9 0x1f8c3cf4d0f84b6)) (q (w 0x11cc2c94d11885a 0x295c1a88b0a9a27 0xabc585c23f140a 0xe4c5d84d15856a) (w 0x2ec635d849d093e 0xbba68bc27f0c6d 0x199268cc1d9058a 0x1c344e58625055a)))))) (q (q (q (q (q (w 0x3476223848c9a37 0xe5a68fc6b70b59 0x34862d785b10d76 0x348e1e784c70771) (w 0x2642484c4b31211 0x1a3c2c78a3104b2 0x1d142f9892b0e0e 0x168c13881f09323)) (q (w 0xf2c1d44d258b3e 0x349e2f4841f0de6 0x2e0a5f9c5bd17e5 0x1da2694c23f1396) (w 0x2972695c0d901c2 0xcc42f84d2d89de 0x140422b8cba9a5f 0x1a2c39e8a9c9977))) (q (q (w 0xc4c11f4a9d8d22 0x1c2c38382611a63 0x31417282ca9a67 0x9c00f822685cb) (w 0x1ff63fe82d8803f 0x2f2635c84571791 0x1bda69ac1191275 0x12ec0a94d37866a)) (q (w 0xb0400e875c9a73 0x34ee23082d905be 0x18d269ec24d0df1 0xb5a31ac28b0822) (w 0xd1a69ec3351a7a 0x55a1a3c239047a 0x5e40574d3f836a 0x12e44b041798166)))) (q (q (q (w 0x350e272897a9a83 0xbca48ac9150915 0x78c1bc4d458d32 0x35260ef89c49a8f) (w 0x352e31086b714f1 0x179c6a6c3270e1d 0x159c326836709ca 0xa9c21581b11a9f)) (q (w 0x35461e683a88857 0x354e39b86910949 0x355635887410d8d 0x355e36985290e31) (w 0x23c26acc1b5029d 0x17bc37a4d5b89de 0x357e17c8c7a9abb 0x163c2c983df135d))) (q (q (w 0x16c41ff8d209ac3 0x358e1cd85609a43 0x16bc6b2c409072d 0x35a630486449acf) (w 0x2f4a6b5c6211795 0x2f4e23184e50d4a 0x2afa595c4ed1655 0x34c16f4d6d8e76)) (q (w 0x35c61c08a169adf 0x11f26b9c471182d 0xaac5114d758d22 0x35e628d892a9aef) (w 0x19ea6bdc4010af9 0xf1c27d4d7d8db2 0x360629489ea9aff 0x2d3c1f586711335))))) (q (q (q (q (w 0x1b1c3408bca9b07 0x361639f85d70c42 0x119c6c3c369182d 0x175e2eb8d6a9b13) (w 0x29a26b5c51d0e0d 0x1c342c7858d0a3a 0x362e55f868f0d4a 0x36362fc84350cd9)) (q (w 0x114435384a715d9 0x363e2538c4495db 0xc8c06681611361 0x32de1f28cb69363) (w 0x2e625cdc69d1735 0x114463a4b998d42 0x352e39d8d4a98eb 0x1eb267fc6b119fd))) (q (q (w 0x1adc6c247ad8d5e 0x20863a188209b0b 0x1f25aec6af16b9 0x1144642407d8d66) (w 0x330e1eb8cc2990b 0x30925c5c6a51715 0x1cec66f4c258e8a 0x34663568d1899bf)) (q (w 0x2372684c2f91a11 0x345f645058a0a 0x2c7635c8b1c91bb 0x34ba4c8c69f1321) (w 0x14bc1fe4bed8496 0x335e2f08cd687fb 0x346a5adc6b716b5 0xeec2204d1b8bb2)))) (q (q (q (w 0x1a242da44418886 0x1ac460844438b62 0x16d61638d088b63 0x2db24c8c5dd1321) (w 0x14a445d4b6d89e6 0xff620c83fc9823 0x118a5b3c6b916cd 0x1645828d2b1622)) (q (w 0xea41d6841d082e 0x13b41dc4b1181c2 0x145466e4d0989ce 0x29843488c069a5f) (w 0xd0c28d870b0e1a 0x17345fa4c07820a 0x269603389a497eb 0x31226c8c73d1345))) (q (q (w 0x2c9c3834c498e86 0x1b842848916964f 0x1d142f98d8a9b27 0x36561ee8a689b17) (w 0x30942c68d978b1e 0x4342464d998be6 0x15da6cdc381089e 0xe042cf4d9d897e)) (q (w 0xea42228ae09b3f 0xdc0f84ae18912 0x368e086848a9b43 0x369608e8117001d) (w 0x12240868387134d 0x1fbc2994da7918e 0x115c2524da98f6a 0x28842314dab8d72))))))) (q (q (q (q (q (q (w 0x6c5b84dad89e6 0x2dc623284630dee 0x36be3ab877101c5 0x7426d8c2f91a71) (w 0x3ec2d54db38486 0xe561ca80508b57 0x1c9639287210d35 0x16da6dac62f0e6d)) (q (w 0x15da544c6b71512 0x1ce44d14d7b9af6 0x36e627785609b6f 0x12926ddc5150e1d) (w 0x15e26dec6b90a7e 0x192a6dfc4350a26 0x34026e0c26904e2 0x92458a4dc3894e))) (q (q (w 0x1bda6e2c6450c96 0x6ac14e4dc78666 0x284e1a98a12853b 0x61c143825f1a61) (w 0x97e0d08925030a 0x10602080450939 0x2c2a0811f1761 0x1b642968718850f)) (q (w 0x14b429789309a63 0x1c4615f87109b93 0x10dc6e5c4310781 0x1a0434a847c9b9b) (w 0x15941e385629b9f 0x1ad43a289069ba3 0xa3c20a866c920f 0x375620b89309ba7)))) (q (q (q (w 0x225a5f4c6b517d1 0x210a44bc84b0956 0x225e44b84a9096e 0x375e36586b310f1) (w 0x376644184b11081 0x35fc6edc7b70fd1 0x186c3af88129bbb 0x22ec4cd83f30706)) (q (w 0x1af444b8dd89bbf 0x73c3b28794912f 0x1e9c3ce81f09bb3 0x378e3588db69bc3) (w 0x192a6f2c88110fe 0x1bc0aa4de7884a 0x1ac435988ac9bd3 0x105c1be83a89bd7))) (q (q (w 0x62c0c8818c9bdb 0x1a5c3428abc8323 0x8bc0118228957b 0x98c130818c9bdf) (w 0x37ce52084429be3 0x37d608e804102a1 0x37de3d987e509e9 0x37e65d883990939)) (q (w 0xb5c16c80191bb1 0x1c641f686449bb3 0x18642d24dfb8c22 0x34ac3ea838303de) (w 0x37f649883b90fae 0x37fe297837d0911 0xe041c18d2b0fb1 0x2de611b8b789c03))))) (q (q (q (q (w 0x1aec0fd83930b65 0x381605c8dae9c07 0x381e29385230fad 0x15d2704c26d0c35) (w 0x269a705c3e307b2 0x79c5584e0d86d6 0x383e29488c49563 0x16ba708c045072d)) (q (w 0x13c2d64e138ba2 0x1f543eb4e158b5e 0x32661c98c989c2f 0x4ba70cc3970b6d) (w 0x17ac4984e1b81be 0x387e33b8d9e9c3b 0x1cba710c3810751 0xdec2214e238d6e))) (q (q (w 0x389e01683789c4b 0x19ea546ca8d0b1d 0x3d40a74e298faa 0x38b602581fe9c57) (w 0x38be026804906a9 0xe5a718c50f0af1 0x11446e14e33895a 0x38d622684889b87)) (q (w 0xfea71bc33106c1 0xd9271cc329065e 0xcc416f4e3b835e 0xcc40e682d69c7b) (w 0x1f463b487d09c7f 0x1e9a552c3811549 0x13ac3794e418f22 0xaf416b4e438daa)))) (q (q (q (w 0x391e08d849c9c8b 0x542724c0670429 0x1d725eec4a117ba 0x72416b4e4b81b2) (w 0x393e30789309c9b 0x278a728c6d30de9 0x19d46cf4e538a52 0x14a42b04e559176)) (q (w 0x37c4af4e57884a 0x46c0108bb09cb3 0x6bc1b34e5b837a 0x397e02483989cbb) (w 0x1652730c2a306c1 0xac0f24e638392 0x399e27485609ccb 0xb5a734c0d5134d))) (q (q (w 0x185c38c4e6b857e 0xdba737c52b1cdb 0x15d2738c7690f96 0x143c739c541094e) (w 0x2e062758b809ceb 0x2c4a73bc7631009 0x1f7c2164e798582 0xec41e585668fbf)) (q (w 0x1d6c3d84e7b883a 0x39f6154805d00ae 0xec273fc34b16c5 0x9bc1094e8180ce) (w 0x1b5426386f29d07 0x231c09388f09d0b 0x1594274841a9d0f 0xcb437a4e898ac6)))))) (q (q (q (q (q (w 0x9144984e8b8dae 0x3a3e2ea84429d1b 0xccc748c29f06c1 0x192c12486449d27) (w 0x1edc3f484f89d2b 0x191274bc52f0f6f 0xf2c3db4e99879e 0x3a7627685669d37)) (q (w 0x5d60558175033d 0x3a7e32283f70a69 0x1912750c3c70c99 0x3a8e2f486f3078e) (w 0x3a961f683f10751 0xd2c3d54ea786d2 0x2aa446b4ea9869a 0x111c6d64aa98c16))) (q (q (w 0x8540e58ea89d57 0x3ab6150806506c2 0x3abe16f81cb0ffd 0x1e02758c3f30771) (w 0x3dc6d84eb38206 0x3ade33785a09d6b 0x38aa75cc065075d 0x13c42114e2b80ea)) (q (w 0x9bc13a85a08847 0x3af627786f69d77 0x16da643c1b1190d 0x1142524ebf8726) (w 0x3b0e27285669d83 0x34d2762c6a50b1d 0x3843af4ec78976 0x154087812e9d93)))) (q (q (q (w 0x3b3601f82129d97 0x3b3e1fb83ed0c95 0x3812768c1ab14dd 0x231c2448ed3807a) (w 0x7410a4ed5888e 0x3b661f8848c9daf 0x1cf45844edb918e 0xc2412587aa9dbb)) (q (w 0x84c10a876504de 0x4a4087836506ce 0xe242464edf824e 0x3472770cc210ed2) (w 0x7b41c48213006a 0x1d2428a8b969dc7 0xd8c0938eda972f 0x19ec275830f0fae))) (q (q (w 0x1eac36b8b3f0656 0x37422387650ebe 0x132c33d4edb81ae 0x3b9e1f98aaa9dcb) (w 0xf02774c52f0912 0x1fb427c4eeb8a8a 0x12342448c21099a 0x111c23284670796)) (q (w 0x3bbe1db84f89ddb 0x3b32778c5471891 0x30843b4848d00aa 0x3bce2758b729d9b) (w 0x7d2187c30f0585 0x3bd6108821504d2 0x3bb43f283f10f65 0x119c1e584cd09f2))))) (q (q (q (q (w 0x3422776c44708ca 0x1574293812d1842 0x4ba77bc44708ca 0x3be6610876900aa) (w 0x123477dc03f0421 0x13e277ec10f00aa 0x8d41614eff8fca 0x132c77a867b03a2)) (q (w 0xdf4611879b0f2a 0x1d6c3b287d900ce 0x1224087810d1842 0x1d246974f018796) (w 0x21ec66f88809e07 0xe041b68f009e0b 0x357636b8d5c9e0f 0x13ac3d98931100a))) (q (q (w 0x3c2e36b86f49e13 0xb342328f0708cd 0x3c1e46384470912 0x744109823303e9) (w 0xd7a786cef51b66 0x8d4119824b069e 0x3c321afcdb303a2 0x1d943cd87950702)) (q (w 0x3c3e06e81290eb6 0x43c08682cd1e0e 0x3c1e2238489118e 0x3c02788c6870b65) (w 0xee2780c4890702 0x121c6108a4307da 0x3c1429787b29e27 0x1bb427c87e50546)))) (q (q (q (w 0x166c33d4f158aba 0x3bfa2cdc30b16c6 0xc4277fc7b31e12 0x20143ac8763017e) (w 0x19dc33786f50bde 0x3bfc1fb859f10fe 0xd74151829906b6 0x9a42ae84871e2a)) (q (w 0x1d663058dc4817f 0x7410a80bf0421 0xf2c7898b43002e 0x111c2328467099a) (w 0x3c1443f40bf9e0e 0xa642f787a31e16 0x1ed4297835d0546 0x2fc77a879b0ff2))) (q (q (w 0x85410882691686 0xf2c7898017003a 0x3c1c2668ecb08ca 0x4ba05fc44708ce) (w 0x357205fc0bf00ce 0x11841d64d5d8656 0xd8a78ac4870252 0x8441a586db0b36)) (q (w 0x14cc76f8db316ea 0x2fc78a8f068b37 0xa84151842c9dbf 0x14b4521835f042a) (w 0x121c7898e07076e 0x1e543f087bb0ebe 0xb34087875b0eca 0x1fbc093859a86bf)))))))) (q (q (q (q (q (q (q (w 0x1e6c3b287951e1a 0xb3408781290eb6 0xecc1da83c50ace 0x111c76f846306be) (w 0x49c06b80dd1e0e 0x3bf21afc0bf0252 0x1e5c76687691b66 0x1b7636e867a8b37)) (q (w 0x1d943cd87951e19 0xe041c187bb8eb6 0x37406b848d00ce 0xb3405f835f088e) (w 0x8446d98212817f 0x35a66b4873286bf 0x214a766c24b0429 0xe7c09740bf817e))) (q (q (w 0x5c0994edf891a 0x119477b855d1dfb 0x119a77bc44708ce 0x1932783c4471dbe) (w 0x9bc1b04f15854e 0xb3c3d58b750c0a 0x13e4265867b057e 0x1d943ee8ef90fda)) (q (w 0x1e6c1c08ef50396 0x43c086839f0eb6 0x119478083cb0912 0x3be622388c708ce) (w 0xdf477c84eb1845 0x119423383cb0912 0xb7c4304ef9888e 0x745a1821506ba)))) (q (q (q (w 0x111c2338ef9002e 0x3c5e06f88609df3 0x24c277cc0bf1df2 0x3b7a78ccaab07e6) (w 0x119c1e584cd1e26 0x3b7e77c844708ca 0x3672161c7650585 0x3aac1dc4ef98372)) (q (w 0x3c4e296852f0da6 0x2fe76f80bf1e2d 0x111c06e836d08cd 0x3c0446340bf817e) (w 0x3b7e223846508ce 0x3c3c76f81af1685 0x1224463810f021a 0xe7c51c4edf888e))) (q (q (w 0x122476f80df08ce 0x6bc2b34edf888e 0x342423183c51e03 0x37406b859b0772) (w 0x148c29384471dee 0x3bda2cdc0bf1dbe 0x2fc76f859b01be 0x1c7c2658eb0817f)) (q (w 0x166e3b28ea90e3a 0x3c62758c35912b5 0x3b7e55588c504ea 0x29e2787c0bf10a5) (w 0x3c5e35b862f06a6 0x22ca78cc7431b39 0x1e5c3ec4f1b8e92 0x1e343ce8f0c9e3b))))) (q (q (q (q (w 0x3c3278fc7b30fae 0x16043ec878d0f42 0x19ec2658f1e9e43 0xe043dd80c11e42) (w 0xf2c223837d073e 0x1d9c0884f1f807a 0x231c1b68f1e9e47 0x83a78fc4470912)) (q (w 0x3c9e1378f2583a2 0x13ac498832b1dfd 0x1fe46ae87a29dff 0xe1c77a879b1abb) (w 0x9a414c82a31dfe 0x5c00e82150422 0xdf44d34f298796 0x3c7c2334f2b86da))) (q (q (w 0x166a78fc44708ca 0x34343d3459b8ed2 0x3cb6186867a9a1b 0x85276bc0171dad) (w 0x2dd2797c0130032 0x2e47978f239e46 0x3c3c5a5875d007a 0x122401e8f1f0172)) (q (w 0x259a798c8c7088e 0x259e36f88770e7a 0x7147784f339102 0x2b7e1a98ade9de3) (w 0x3cd643f82a31e09 0x122479bc03d0eb9 0x3b4a79cc8c7088e 0x231c23184890036)))) (q (q (q (w 0x3b4e78f8f0f088e 0x3cee0e5832f05bd 0xb7c10a835712b5 0x3cf600b801d05b6) (w 0x166a725c0e11c95 0x119c79d83cb1e7a 0xfcc36c83b89e7b 0x85279fc71f0e3a)) (q (w 0xfec79f4f418492 0x1eda79fc29106ae 0x1c7438f86d907e6 0xe040fa82129e87) (w 0xd343d3879d073e 0x3cfe5a58f3f1e86 0x3bd23ddc01b0f75 0x1d727a2c39f0702))) (q (q (w 0x3ce27a3c03d01c2 0x3cfa7a4c0d901c2 0xf2c4638489007a 0xb64223846508ce) (w 0x13ac1968ede9e7f 0x3ce416082d91e7e 0xf2c24481cd0396 0x3b7e223846508ce)) (q (w 0x3cf616d82c11e79 0x231c244803d1dbe 0xf4725844708ca 0x3cc446384470912) (w 0x24c0284edf9e1e 0x1b6c184871c9e7f 0x3aa4138871e9e97 0x24c41cf8b370426)))))) (q (q (q (q (q (w 0x3d2c27684e70fa6 0x3ce416082d906fa 0x119c24481cd0396 0x119479e844708ca) (w 0x231c2238489007a 0x111c244803d1c96 0x3b7c7878f31118e 0x315e62b887a9dbf)) (q (w 0x246c44f4f319102 0x29c42f988b31396 0x192279cc3690d4a 0x1926149821304e2) (w 0x3cf631085831a3d 0x7343ae4f4d8ba2 0x3c8c10a4f4f807a 0xb6c15f8f37002e))) (q (q (w 0x1224233803d1e9e 0x227a791c8c7088e 0x193479c88b30e7a 0x16542f385f30736) (w 0x15fc1b484e50d4a 0x21fc22384cb0cf6 0xa4413383310392 0x1f941be87b29e73)) (q (w 0x1f527a7c3cb09f2 0x3ce433d87a70702 0xca41988f4f0996 0x385a79cc1cb088e) (w 0x1b727a8c37d0702 0x1b761be8f510fa6 0xb627a9c7dd0cf5 0x3c8c16082db1e72)))) (q (q (q (w 0x111c244846508ce 0x3c8e76f8f0f1e3e 0x3ce614d82930f4d 0x1f5a7aac3cf0be1) (w 0x24127abc4f309d6 0x272c55f49058d4a 0x3d6e28a889e9eb3 0x1eea735c32d1cd5)) (q (w 0x3bba3ddc381073e 0x2e47a34eef8766 0x3c3c7a44f478912 0xf1c6884f499e46) (w 0xec477a82a10546 0x3b5400980191e5e 0xdf41c087bb08c6 0x2e43ae4d11888e))) (q (q (w 0x2e47878d109ebb 0x111c244803d1e46 0x7d2688cf49118e 0xdf41c083b90f42) (w 0x3d261e686f89e47 0x34ec16783290db9 0xdac10a856109ce 0x122401e839f0736)) (q (w 0x34ac68442cf888e 0xb3c2318f5f88ce 0x12241be88c7007a 0xd7469d42cf888e) (w 0x3d7c01e839b0aca 0x3d7e1be803d088e 0x3d7c6b1cd6308c5 0x3cb416c4f5f888e))))) (q (q (q (q (w 0x3d4479582c10dba 0x34ac23386dd888e 0x111c27384ed1a12 0x3d7c1674f2d86fa) (w 0xb3e22388c70912 0x122416784ef1ac5 0x344476f8f0f088e 0x21bc67d886a859f)) (q (w 0x8541518f3510e2 0x3c3c76a80130032 0x344427784e51dbe 0x3b4a688c2cf1e3e) (w 0x227a167cd11059e 0x315c688c73d0e76 0x1b761c186dc9ac7 0x3b4e62b873b10f5))) (q (q (w 0x11942728ed590fe 0x32c5384edf888e 0x33e43a48f1f864e 0x3c7c4954f358be6) (w 0x1a3c7314f1f8be6 0xc9c160870f05b6 0xda42728d3b0222 0xd41d74e638d4a)) (q (w 0x398e2438e631ebf 0x1de473186dd0919 0x3cd4452855b1c0e 0x3b7c45c88b30be6) (w 0x133427283cb06d2 0x1b76223846508ce 0x3caa731c4e51da5 0x3d6276fc36b0706)))) (q (q (q (w 0xa3c20a86690c52 0xec01a8213075e 0x17cc36f84870eba 0x1e6c1698f449eb3) (w 0xe0c267875b0cf6 0x3d642468edf1c02 0x3d6c06c80e1088e 0x123262bcd1118ae)) (q (w 0x111c39d8f591dbe 0x118c62b852310f6 0x36407084471cc6 0x2c461c18b1098af) (w 0xb3c36e8c5710fd 0x10bc5c24c579e1e 0x70c6df857917ae 0x22b2700c5150e92))) (q (q (w 0x18742c885a50ba2 0x84c10882910392 0x1d7c40b803b006a 0x3b7c70387d3091a) (w 0x149c459844706d6 0x34aa731c3690a46 0x398c2318d091622 0x17cc70088a50a4e)) (q (w 0x213c45c88b30d4a 0x1b7407080d918ae 0xb3c2908f0f088e 0x2c4601c8efa8dbb) (w 0x123401d80350421 0x3a6c2334b119622 0x10b2700c46518af 0x2c441d782d51d5a))))))) (q (q (q (q (q (q (w 0x34ac3f08edf00b2 0x111c1dc87d30f6a 0xa840d947e181b2 0xb54754836106c6) (w 0xdac3f04e638396 0x10bc5c28c548fc3 0x14843a481bd0af2 0x111c23184e5059e)) (q (w 0x1d2477c4b8590ee 0x1edc1e18b85108a 0x1af43f0846309ca 0x3804290848108be) (w 0xb3c294852d0a5e 0x21ec2238f0f0dba 0x156c3db46dd90fe 0x3cec1e58b150c9a))) (q (q (w 0x3b3c2328467099a 0xf3432647e18546 0x3a82756c3c5170b 0x20e2750c7b7079e) (w 0x1b7c10a8dcd00ca 0x179c53887070392 0x6f42bc84150c9a 0x1454151883f0d4a)) (q (w 0x9c6874a7190ee 0x21dc39e88809a1f 0xda429084c514e2 0x1fbc75687b494e3) (w 0xa8c7678a710a66 0x3b3c2638ea094e3 0x118c538887e9d43 0x29c615184471d42)))) (q (q (q (w 0x2e1620d8b850771 0x157c32683cd1629 0x2c440e582d506ce 0xa8c7678b851a56) (w 0x2e1629184470fc2 0x34ac1b382d51621 0x2e142318d090aba 0x111c3f082a31d9e)) (q (w 0x2c541978360970b 0x334c3268717079a 0x2c42756c2a31d9e 0x1f4c3c58d2b1cc6) (w 0x14b475683c50772 0x2e147508a7108c6 0x111c1518ecf0fc2 0x1b7636e82cf1e1e))) (q (q (w 0x17ba3f0cd4d05b1 0x2014538c3b91d9e 0x1ffc3ab87690522 0xb0416f81cd1e76) (w 0x2dd40f44b8585b2 0x7a63e9893100b2 0x84c40282910ec5 0x334c01a803b0bde)) (q (w 0xfc41f683f7091a 0xafc37a8b8503d2 0xcc479d82d90ce6 0x14cc55185a483d3) (w 0x24c43ea87ef03d6 0x7a25c2c7d70f6a 0x111c23284cd09e6 0x1d747a2848c83d3))))) (q (q (q (q (w 0xb4c588875b0f36 0x353606c80e1088e 0x1d7c7ab875d1db1 0x36407084471622) (w 0xb4c6a684631cc7 0x29c26a6c1e9088e 0x3bcc69e86f9079a 0x203c1988b3f16ea)) (q (w 0x160c3108e1294e3 0x1d945384e138d6e 0x353406c80e11a56 0x1232538c1e908c2) (w 0x3ab61f883ed1ebe 0x3bcc7a484471b52 0x29c458882d512f6 0x1b740f4844708c2))) (q (q (w 0x17ba77dcf0f059e 0xe0c02c880d142a 0x148c37c83cd0fa6 0x72c16a8efb0a4e) (w 0x7a42308a711622 0x111c78782cf0dba 0xfc4088848c94e3 0x1c1dc877b1df7)) (q (w 0x36407084471a56 0xe0c02c83ac800f 0xa441518f088ef7 0x3aa42994f0989e6) (w 0x1ed43f78f0906c2 0x13cc26384ef0fa6 0x6cc1a783628a67 0x1eac11b87890f7a)))) (q (q (q (w 0x17bc3ea88089e13 0x1b5c785867b0fab 0x169415082911e12 0x334c01a803b0426) (w 0xfb41fb852f091a 0x13bc223853307e2 0x1f5437a4f0b89e6 0x3c2c00347d58cf6)) (q (w 0x13cc73181cb05aa 0x35345388463098e 0x1b741678f0f03d2 0xe7c78641e9888e) (w 0x30436ec48d15b2 0xf2c6d44a718ed2 0x344478d88a49a9b 0xfdc43f8cd31e62))) (q (q (w 0x34462728d4d07da 0x3536433874910d5 0x1c5638a860b1ea5 0xb3c2668e971a21) (w 0x111c23284670796 0xd7c01d848c9a23 0x1e541c18e6380b2 0x3c2e0008ead0fa6)) (q (w 0x3b4c36f82a31a9d 0x21843548d4f9102 0x1194272855b0aba 0x3444294887f088e) (w 0x1b72688c1e9059e 0x1b7605c87950f3e 0x111c3ae87bb0919 0x3c1443047bb8036)))))) (q (q (q (q (q (w 0x6f467b4f0590fe 0x1c1c2f3883f0c9a 0x218267bc6df10ee 0x1eea786c87f1e66) (w 0xdac78587d30dba 0x209a36ec4470036 0x15e4625841515ae 0x353436e846309ca)) (q (w 0x6f4290844710d6 0x118a625c867107a 0x353615186dd1d42 0x14bc29684471896) (w 0x1a3c2c64c4b9e1a 0x21dc3a4887a9e37 0x21dc697887a9e67 0x111c6a68c4b1e66))) (q (q (w 0x21fc786852f0a5a 0x34440f482cf1e1e 0x148c29386dc9897 0x156c2ae8d4e9a5f) (w 0x111c697846309ca 0x21fc43086a90a52 0xb3c7878d111896 0x18bc6c84c4b83d2)) (q (w 0x17442c64d118d6e 0x353666988b09a5f 0x19326a7c60103c9 0x160c6974f0d8546) (w 0x1934136861e9a5f 0x9340e84f458c8a 0x19ec18587a49ea7 0x3d4c3c687930b02)))) (q (q (q (w 0x1b742678e851de6 0x1400d8c4b017e 0xb3c0f48ead1622 0x3c823d2c447040e) (w 0x2ec246867b073e 0x2fc22387bb0172 0x133c00d820703d2 0x2fc0f482cf0dba)) (q (w 0x3b62267c7a5040e 0xb3c3d284cf1eba 0x111c10380bf0036 0x1e4c1f88e62899f) (w 0x38c3b887730f66 0x36a23d2c0050002 0x2ec1f88f51186e 0x2ee7ae8daf091a))) (q (q (w 0x1e7c3da87671df5 0x4c00c8ef50f36 0x2ee3d280bb0006 0x3a3ddc24f0bdd) (w 0x1e4c6d94c37822a 0x36bc3b98b111dc6 0x2fc0f4844701c6 0x2fc36e40e3840e)) (q (w 0xb3c291852703d2 0x1dce2238ceb040e 0x133c07180b915b1 0x38e22384630036) (w 0x381424683f11b51 0x1dcc05f81e9088e 0x13cc10382cf098e 0x4446ae8776899f))))) (q (q (q (q (w 0x3bfc1f8848d0eef 0x3cbc14882990546 0x13cc3d284cf0006 0xb3c22380e3098e) (w 0x1dcc10380bf03d2 0x133e71487a681c7 0x2b623c9c32b0dde 0x3aac05d87a51c0a)) (q (w 0x7a429687730da6 0xb3c05f80e3088e 0xa8c77f40bb840e 0x2ec79782910532) (w 0x7a422386dd08c6 0x14bc2968773017e 0x38c3698eab059e 0x6cc1b240bb840e))) (q (q (w 0x83c032826f01c7 0xa443cb878b03a2 0xccc79087930fb2 0x38a36ec6ef0cf6) (w 0xd3c1d780650416 0x1eac11b87890f7a 0x30436e85a503d6 0xfb41fb848d0eba)) (q (w 0xcac7858da907e2 0xa8478440e38666 0x1940d942378522 0x7443ca87890dbb) (w 0x34323b9c20f0426 0xd841b3877304de 0x8de3ea86d7046e 0x82c3b9c1b306cd)))) (q (q (q (w 0x203c3c583af00ca 0x169433786f50bde 0x6ca105c2370b3e 0xd3c3df87891d72) (w 0x8cc14c836106ce 0x1d74060820b046a 0xfb41fb848d19a6 0x38c7858da907e2)) (q (w 0xb3c26680bf03d2 0x2ec23284f31ab6 0x1dda071c207088e 0x123414882990546) (w 0x7400b8f29042a 0x119c7858d5b0006 0x2ec266846509e6 0x81c05f82cf03d2))) (q (q (w 0xccc5c2420b888e 0x1b7410a42378656 0x1bd414c824d06ce 0x19ec7a882370a66) (w 0x1e5c3d0878b14e2 0x38c29786d31e26 0x2fc0f48f0b0416 0x356c16784cd08ce)) (q (w 0x111c05d846509e6 0x2ee1038c4b040e 0x2fe138826f15e5 0x20ea071cb9710f5) (w 0x1be20f4c0bb1e1e 0x82e19382f3157a 0x7642ef86ad17f5 0x7542fb858e846f)))))))))) (q (q (q (q (w 0x17dc2c842cf8bbe 0xbb2299c5df03aa 0x82e0ec86ad0416 0x34c36ec3431899) (w 0x1e265df8afe8eef 0x24623c9c3531881 0x19f449147a58c02 0x1efe06f883e8f7b)) (q (w 0x2cf43d547d590c2 0x248e3ea88f09233 0x164248ccb3f1231 0x1bdc2f386731c9a) (w 0x8dc4294a718df2 0x349211bc36901a6 0x1fc0184abd9682 0x319a5cbc1d7170b))) (q (q (w 0x19cc70382d71a7a 0xcc437c86f7079a 0xd8a5fdc85d10a2 0xcc448c836704d6) (w 0x157c3e9886110fe 0x118c2918527078a 0x12ec0ab4919888e 0x34c22f882900ee)) (q (w 0x6a42ac86bd0902 0xcc437c4c418362 0x3136430887f1897 0x1bdc3398d3d0bdd) (w 0x250c43f8c4d0662 0x148c29387d3101a 0x214a633c0bb1282 0xe42464ceb8176)))) (q (q (q (w 0x35c61081310ed2 0x20fc6aec447035e 0x6c29185270772 0x2132702c44708c6) (w 0xda41e28f010416 0x111c23180d31c0a 0x21ea726cceb11e2 0x118c05d823713e6)) (q (w 0x3a11bc8f1088e 0x45408c8077172e 0x6a40d88db11052 0x1af4240845f046e) (w 0xda447880d30ab2 0x3934675844708c6 0x2e5e105887e846f 0x73c726c67305ad))) (q (q (w 0x21ec19885eb0dee 0x398e430887f189a 0x118c00d8c4117f5 0xf346264bfb888e) (w 0x24645fd85669883 0x2ec47882371246 0xf14780883e846f 0x118c05d89411c0a)) (q (w 0x398a48cc8f1088e 0x381c63387910c76 0x111c231801b0176 0xdac48c892311e2) (w 0x8de11b844708c6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1927051767851252924137896237244422),(15,6789194545579405975685),(16,7969822190145161576581),(32,999917878961578119),(35,113260906021007),(62,9187550532977523703905),(71,108313439240333),(78,62871780364736985262334088),(82,1153058409375523029),(93,544992735355641897),(95,69827377356839),(99,75264709141079201391853694),(101,90713736257556),(102,12081062043),(113,9335065910730000859248),(118,117108257235078),(145,7674638263316085088398),(157,1013422079700615318),(181,130300517498933),(186,549712177088217122676359151752),(188,7674638250120938897544),(190,72845455256526777146785932),(200,1004423675800354956),(211,563000534983155732),(244,6198790622437203173461),(257,131404995559591),(261,59244154378180405895340124),(262,53332622442513),(267,9003002017000365129861),(270,508933148923707417),(283,623958353643234669810112192597),(303,67103500276664964442407060),(323,1040455223477985427),(334,32988368936977),(348,1080961229026295973),(353,2140056527769685770244),(359,1099010815397568681),(369,990895282853150867),(370,102266997989525),(374,846777897163456660),(379,101167217877125),(391,1819488887564034066),(395,1135011022027194523),(399,563017031214342189),(400,1121523864994226360),(401,9076897086833086128283),(402,1126004373065261234),(411,4575067281746565644332),(419,138551150149807),(426,9371945884229978734734),(431,88255421988844984502124548),(458,569517103203430547493825347719),(476,224306412503116),(478,508963939007643716),(506,38387453479846891496267846),(509,224854020571180),(510,69826572378191),(525,1837530776884428881),(529,563003284902903825),(533,76473782561602588541460497),(544,131956429430928),(545,1071984270166769830),(557,1126021967399051411),(571,990910679573102740),(575,9261364524272049627284),(584,73753035303646262333161492),(586,594278926303732227210487120008),(587,9445746397715198877729),(588,83018967040070),(590,999917878962077846),(593,1148557009912430812),(614,52232909922324),(615,36876001003364285214474284),(622,9371954918370892693659),(624,116562259910788),(642,1153060609002791125),(665,132504305901737),(666,4649007398023202455628),(683,628941247698974383220416757902),(704,26106183779),(707,77380587633871627113431205),(708,73753072152125359902728340),(712,129757942939812),(715,131401304367238),(717,2576098780501477326252078119567364),(723,990910679572709445),(724,68010194893611054185111712),(725,65288783476248604302254213),(728,140204444623032),(730,99517144965267),(747,1148554810352263394),(770,468400752277372953),(794,131957436235919),(804,34156139369251540314693640),(812,382835108740366361),(813,77682782190773638266167432),(863,53332488618001),(870,1153058409375531192),(871,192970331111500),(878,1139511872942579860),(885,936832844864536709),(894,648580475258650656),(902,1153060608667254972),(904,382838957635182617),(906,122106193763040056035655730),(913,544997684566949905),(914,77682892848727232232439986),(921,1153061708313116862),(922,968391031027835033),(939,213856219611140),(940,2576173062949496708950326680076364),(941,216055242866692),(942,108099036648620036),(943,218254266122244),(944,73751411801025942761144454),(945,213858904293420),(946,222652312633348),(947,3318039),(948,224851335888900),(949,7748447747163028619411),(951,3350793),(953,10625756965009499553808),(954,3350805),(955,1139511872942579733),(956,3252503),(957,468422194566078471),(958,1153060608666992819),(959,3350807),(960,990910679572709509),(961,3219739),(963,3318043),(964,77380661420849022000414892),(965,3350817),(967,3219749),(968,3252517),(969,1153061708514443439),(971,3350821),(972,3186983),(974,3252519),(976,3350823),(977,216057927548972),(978,9445881522748866920621),(979,217707194990636),(980,1769946542883889170),(981,222105241501740),(982,990910129817165977),(985,213861052039244),(986,216060075294796),(987,4575224926977527496780),(988,8191322747111268819079),(989,1639371844329504829),(990,1112492474403037332),(991,83568588398613),(992,3350847),(993,9445872477612233072813),(995,3252549),(996,3318085),(998,3252551),(999,3318087),(1000,179771359150084),(1001,222657145061452),(1002,98966247743509),(1003,217709342736460),(1004,27381252195),(1005,26374619235),(1006,27112816739),(1007,33853465129440271045066768),(1008,626473226745202411854532853780),(1009,3318097),(1011,3219805),(1013,3318109),(1017,3318111),(1018,7859263343236157448361),(1020,3219821),(1021,54429382639636),(1022,18135842856281024290144260),(1023,18135842856281025699545094),(1024,9445818464106941522125),(1027,77380587633871627382128813),(1029,3285357),(1034,1035926876180766772),(1037,1787976885586771972),(1038,1787980734951243780),(1039,8855473082259450224692),(1040,9408924968811891458255),(1074,828761849185075333),(1099,1121515609998917656),(1117,56631157776466),(1118,463924093772251215),(1119,131956831363177),(1120,1139548160517644476),(1121,846777897163497605),(1122,69827377741886),(1123,51682885672982),(1124,779213455983067284),(1125,563009333223923780),(1126,69825297276990),(1127,9408812373322977894598),(1128,56631157776406),(1129,923346238124015764),(1130,1071984270166614182),(1131,572024230469492798),(1132,117112149426308),(1133,1153061708313116883),(1134,9187514495383337353363),(1135,17593863946257),(1136,123710025089228),(1137,15101321420),(1138,51682885394454),(1139,117107988676740),(1140,62126433763345),(1141,5192923331459341326499108607402132),(1142,71334740735372763992096820),(1143,9445881522748330311893),(1144,50583374045204),(1145,9408852906269715611798),(1146,140202162692249),(1147,9002984003701568995476),(1148,84122774159492),(1149,10268893316),(1150,134702322122872),(1151,9445872512251077689564),(1152,8302007711854148894856),(1153,8302025742199402438809),(1154,1153061709319733436),(1155,9335174030110970544343),(1156,9445854497302006997205),(1157,140200551858348),(1158,77078356174465470442569944),(1159,4464621033075656753200),(1160,9335174032859279851704),(1161,1108009217821393049),(1162,572017632124526614),(1163,1153060609606779061),(1165,9408979022453115945148),(1166,2875675),(1167,68727664902197),(1168,855768601864618126),(1169,810731501985128533),(1170,999883789940473998),(1171,42041906573270440252408935167459459104),(1172,5071211541165059919798140304507035),(1173,1153060609002799292),(1174,139104663568468),(1175,139104663273524),(1176,3320765255823988736044),(1177,9445854496202025525432),(1178,1098981675520925843),(1179,117110136283270),(1180,12818186272),(1181,972861642219094152),(1182,1139529467276443796),(1183,14832804046),(1185,101715093651496),(1186,1841985443277717510),(1187,105015844151461),(1188,101716168220792),(1189,9445872508950931939516),(1190,47834460618772),(1191,9408979025203170181304),(1192,9297843613625530097688),(1193,9445854497302006636713),(1194,1013428677844189334),(1195,69825498669118),(1196,9335052421375286984858),(1197,69825297104947),(1198,16980353230),(1199,382843355748802580),(1200,9408961008054606430392),(1201,572019281996005438),(1202,70126220762169645747732615),(1203,140204712566880),(1204,79172420993056),(1205,77380144848956864553394345),(1206,436895898602676292),(1207,105010944090144),(1208,74357940935341591244529842),(1209,121504424476732),(1210,9371909852130196578344),(1211,9187586561773535666329),(1212,1139538264241840292),(1213,69827377725500),(1214,1099005867595538637),(1215,73753330478607133639844046),(1216,136901614051380),(1217,136901613223960),(1218,1121531562716496056),(1219,84122639843460),(1220,10268876934),(1221,69827377725493),(1222,7969822195093433688197),(1223,81919790981188),(1224,9335174030110164943016),(1225,45633759518740),(1226,69823731201487537983512728),(1227,201766424133708),(1228,33854018585810625662386222),(1229,572010484829143110),(1230,572010485097619526),(1231,108308875313222),(1232,53332622835729),(1233,9445881522749001547998),(1234,83572547723273),(1235,3320765255821304053764),(1236,2140029502323630850052),(1237,3320792278522472734724),(1238,76171329727821077353693380),(1239,623994324093810174514053849224),(1240,628949711360505988119847665819),(1241,139100905971886),(1242,1067415241073754160),(1243,130300517498940),(1244,572010485164728352),(1245,178676679950412),(1246,572010484829167686),(1247,1148553160883421371),(1248,1126021967399051474),(1249,16980336855),(1250,1139538264241578148),(1251,14967038156),(1252,8117414157133011886213),(1253,16980091054),(1254,67623992074260),(1255,130300517498972),(1256,109413085282471),(1257,9335178535359059820717),(1258,945853788350218387),(1259,69827377856604),(1260,62128917299292),(1261,76473634987712128990462130),(1262,62870046267194771252543621),(1263,139104127500494),(1264,6789122479188066099209),(1265,62128917299232),(1266,62126433837088),(1267,11878760480),(1268,9445881521099734106327),(1269,53332622934041),(1270,761192459464155270),(1271,1153058410315186392),(1272,201764276387884),(1273,62128917282848),(1274,9445818464106941382829),(1275,633898146676441616215547707565),(1276,1153058410315186360),(1277,495453140528291910),(1278,4058752127208035762198),(1279,1044959372659425413),(1280,53330475188249),(1281,563003283896442905),(1282,140204578291884),(1283,73753182742504063771115668),(1284,66498890031610683836121220),(1285,101716705206406),(1286,508963937195270152),(1287,68723033899040),(1288,62125158744072),(1289,9408839390520346411162),(1290,508960088904769544),(1291,508960088904769561),(1292,130300517253180),(1293,38387896282777701094899756),(1294,1139532216055480524),(1295,68727664943149),(1296,563017029805252677),(1297,7674638264415596716168),(1298,62128917299225),(1299,572019281593294873),(1300,131947905663008),(1301,238708374114467845),(1302,83015275585544),(1303,508960090515308561),(1304,1121526065158439108),(1305,1121526065158438981),(1306,50583239548948),(1307,999903583431557270),(1308,53327991832584),(1309,73753035303646265017598037),(1310,4132561614353581309996),(1311,572024230469492830),(1312,1040433780048076967),(1313,468418346409599001),(1314,990912327162527892),(1315,130306356584580),(1316,130306356584585),(1317,9445854497301537136824),(1318,53332488224785),(1319,563000536660877337),(1320,75566940623001156505264275),(1321,563003285439946777),(1322,468412848717242393),(1323,12685058222),(1324,141304224751742),(1325,68725651431484),(1326,563000536661000252),(1327,1157562001888608368),(1328,77380587498732848476881044),(1329,563003286044188704),(1330,140202498285778),(1331,75264709168105747025502392),(1332,116561924366501),(1333,382835107532316680),(1334,139103053717710),(1335,62126567981073),(1336,8560172024453847810101),(1337,9002839869819446468756),(1338,9187577559523090243768),(1339,141304224751728),(1340,9445881522749001547966),(1341,136904701427878),(1342,131947905663001),(1343,572010484829044758),(1344,8117414164280642797713),(1345,32988100558865),(1346,572019281995628561),(1347,7674638252319962153096),(1348,77077544414117043620905126),(1349,74357239914028594649227462),(1350,73753182904654541010337960),(1351,139102651064473),(1352,972878684850667668),(1353,563003285440167968),(1354,9076811516241478590614),(1355,999903581149773966),(1356,9076811514592278274246),(1357,1153058410180960440),(1358,1148557008301613246),(1359,1144046262788087982),(1360,8117414164280978440340),(1361,38387490413869084560539692),(1362,468430992404308006),(1363,604180027954741832651149353093),(1364,4685981958661636407358),(1365,69827377872990),(1366,9445746394417134698656),(1367,77380144799408473029337248),(1368,9076870067985173766183),(1369,972894630654935133),(1370,136904701575352),(1371,846777897163456665),(1372,508963937061052424),(1373,990895284665188500),(1374,88859885128367218314510359),(1375,1153060609606951100),(1376,8855473099851636269140),(1377,1080981565830127687),(1378,9076843046387410083975),(1379,8191210148874247389319),(1380,1153060608667197628),(1381,572025879736934494),(1382,5030646720749273548753976197185702),(1383,1022420481855627428),(1384,1022418282630906004),(1385,9408852906269715513494),(1386,1085494518219325606),(1387,468418346275381265),(1388,56630687973398),(1389,1153058409979510968),(1390,495453140528324646),(1391,9408839372927153651857),(1392,4949452701289053749914950640992326),(1393,4685981960860727042096),(1394,9408965512753543889007),(1395,72846082459336082153635976),(1396,6494006103054195196039),(1397,1139547611433148600),(1398,1139534415213011092),(1399,1108016365787996358),(1400,73752444949314401467441285),(1401,69827377872958),(1402,77380661402831873436532908),(1403,77380587593326035186917524),(1404,9445881516150925017260),(1405,1130537662727880868),(1406,62128917282841),(1407,9445881518899099713708),(1408,6493974569610130817105),(1409,7047444454062500708488),(1410,3136320334185749331972),(1411,508963939007627272),(1412,9445881522749001416894),(1413,140199880671404),(1414,4685972947612547407904),(1415,14429888659),(1416,3837314625581896466439),(1417,387322213545590788),(1418,4575283472122610548780),(1419,572010485097603104),(1420,1148557009375387838),(1421,1153061709319692478),(1422,633902378470248625024578281678),(1423,1148540514956067020),(1424,3099287204209620992004),(1425,9003002018649834406069),(1426,1139529467276443829),(1427,633901773896676370955582980116),(1428,6494033124651959386247),(1429,508960089911697440),(1430,22542136057878),(1431,68725651243067),(1432,9408965508355497582782),(1433,14429642884),(1434,69827176046639),(1435,69825296998447),(1436,9408979023553701462238),(1437,1139542110049312935),(1438,68725651120160),(1439,8389361723),(1440,468430992672219143),(1441,382828510462550021),(1442,468430992672809039),(1443,77380661380308928101482672),(1444,2515249074903823188992562502352900),(1445,8523595835),(1446,9003002018100078477460),(1447,572024229395554336),(1448,69827377455136),(1449,14967038078),(1450,468427692862652424),(1451,22542136057876),(1452,468427692124020744),(1453,631425591586668718407550746814),(1454,990910129817288885),(1455,972895727079120967),(1456,14610325770565971460142),(1457,69826370846779),(1458,77380661434359820882550991),(1459,9408979020803647135925),(1460,66800826171964430826479758),(1461,8892262985418631422092),(1462,68725181653069),(1463,15053047628335000698926),(1464,2535603285634474602736541807820806),(1465,68725651497020),(1466,222105241526313),(1467,69822209974304),(1468,567488191557648428),(1469,9408947493957323702462),(1470,9076798001594171441302),(1471,38386863166017186210103340),(1472,68725584339012),(1473,9335151509363249086651),(1474,7231862348606625349765),(1475,105011884048467),(1476,7674638256168252850309),(1477,1153060609002537147),(1478,108308875231240),(1479,633902378211985201893505482950),(1480,77380661402831873436410028),(1481,1824027674583752780),(1482,1783495277937418316),(1483,76169558588160380731818076),(1484,1121517267924459668),(1485,1148557009912430780),(1486,77078245480477032680317118),(1487,1080987069898653895),(1488,9261364504478491115668),(1489,9076798001593969074199),(1490,138544975421525),(1491,68722698330144),(1492,74357498236005667501834374),(1493,73752444949314404689027219),(1494,633902378359595187678180262094),(1495,1153060609606459485),(1496,8523395679932774531204),(1497,52292129844532700460974216),(1498,633902378211998715990989471889),(1499,8117490733720645304465),(1500,9445881522748665798861),(1501,7674638264415596716172),(1502,8892267488468502978700),(1503,9445881521099734130863),(1504,9408961008055680303320),(1505,468427692862636064),(1506,574473697957081921931403395206),(1507,468430992672694351),(1508,1148538315999994054),(1509,9408961004756541432034),(1510,131407076188294),(1511,9445854496201354182809),(1512,53332622385169),(1513,76473782548133020070199364),(1514,9187451443338951557268),(1515,76473782561672966145056988),(1516,122601385640006),(1517,9335065929974743072916),(1518,40878426359450087458638480498427609236),(1519,127556503502957),(1520,1085495067304034468),(1521,1148554809278136473),(1522,972894631594852500),(1523,689131017068421252),(1524,9335174030109896794296),(1525,1099002564899086405),(1526,13429720619805472890917),(1527,689131017068421254),(1528,972878684850626695),(1529,62129319985231),(1530,126455112474729),(1531,7969822190145161560199),(1532,7969961814928219381908),(1534,7674638263316085088392),(1535,135805256892580),(1536,9003096603038974386349),(1537,1080956277666684968),(1538,9445854496202495418552),(1539,1153060609204068533),(1540,5132053810961823121390707389276308),(1541,84122639941766),(1542,1099008067021627556),(1543,572013784035156053),(1544,572013784035156050),(1545,56631157776469),(1546,6789122479188201316485),(1547,136905037242564),(1548,9076770979996407218326),(1549,12147925126),(1550,136905171460193),(1551,414377900465627161),(1552,1842020078028251140),(1553,28413077566733106960080900),(1554,1139547611097432248),(1555,9003002018649834405957),(1556,1148557009912316094),(1557,9003024538847128756372),(1558,9445872506202488479932),(1559,508963937195335697),(1560,563003285842878496),(1561,563012082338471968),(1562,9224480056519031406770),(1563,84122774061188),(1564,9003002018649834406021),(1565,9187469459386929922181),(1566,53327991848980),(1567,136904700715105),(1568,1135006068318511173),(1569,77380661294717441678770326),(1570,990910679573217428),(1571,8302034753247350751377),(1572,77077913344508114605703313),(1573,68726725247029),(1574,138550545580124),(1575,846776247090618516),(1576,9445881521099398504670),(1577,1153060609606951005),(1578,1153060609606951132),(1579,307038147393944827686363447316),(1580,9445881516150522241214),(1581,8191295734861366821014),(1582,544974042382540808),(1583,8523368657784919343254),(1584,9445881522748867354812),(1585,1153061708313141438),(1586,1153061708514320574),(1588,9335065929974743187604),(1589,9335178535359059959996),(1590,1148557009912340655),(1591,1139548161390158005),(1592,1153058408301527209),(1593,9076770979996205965462),(1594,1121518367436087446),(1595,990895282047778849),(1596,9187325324955051303060),(1597,6789163011584847675537),(1598,9445854496202495418584),(1599,633902378359608698477062373582),(1600,9002984002601856114836),(1601,72846488539946319787458735),(1602,9408960992110882447510),(1603,53330475032593),(1604,9445854496203099398360),(1605,1153058410180960472),(1606,140754200355032),(1607,8302007727800557535380),(1608,9076798002144061571207),(1609,8191327264457945718919),(1610,999917878962151559),(1611,1121518367436087431),(1612,9076838537839242788999),(1613,9187577559523157352663),(1614,9335151512112833773732),(1615,8744680027829260558468),(1616,1153045214564942040),(1617,73753182904654541614424245),(1618,1153061709051396312),(1619,74357129229057803783684231),(1620,1130525566757953671),(1621,6789122479188067025031),(1622,572025879736934462),(1623,9445881507354093682848),(1624,77380661308244735987212496),(1625,9003002018649833898131),(1626,8302007728900203028615),(1627,138554573168781),(1628,1099005867930976420),(1629,1139534415481462938),(1630,9408852908469007302810),(1631,1153061706366836926),(1632,9445872510601273245907),(1633,9445872495206566863053),(1634,9445854497302812229801),(1635,1013431976446263501),(1636,62129789796369),(1637,1135039063399170237),(1638,9224385468831423414426),(1639,9076798003793396162695),(1640,75264709168100248393285801),(1641,508967238012370985),(1642,1076422440328495145),(1643,77682819084261787967070377),(1644,1121517267924459673),(1645,8892253978219376681096),(1646,1153060609002799285),(1647,140204713058485),(1648,9445818463007429746864),(1649,122602056712224),(1650,77380144848956864486310063),(1651,77380661380308926557970608),(1652,609136020754362200886062203014),(1653,756671264831758421),(1654,1108005919353659542),(1655,9076798003793396162710),(1656,8302007711854148894868),(1657,5132068673496107718019775329861680),(1658,53330340872209),(1659,348491518001460442346488354661272771756056),(1660,1139543211977179324),(1661,140204713058524),(1662,13503584177088541343783),(1663,1148557009912266936),(1664,9335065929974743187652),(1665,1148557009039925461),(1666,8302025743848535490655),(1667,9335178535360133562461),(1668,1837521980522930254),(1669,9445881522749001154671),(1670,3763397025106856566790),(1671,98967322140813),(1672,9408979015306290380975),(1673,73753035303675407981904021),(1674,1148550408278778001),(1675,1144046262788145329),(1676,846779546632364201),(1677,77380587593334832286630057),(1678,47834460635158),(1679,9408911461862038323398),(1680,71939646596776409890603142),(1681,1837528577726980174),(1682,88859885128367218314510342),(1683,4612235519711314026566),(1684,9335151509363248971948),(1685,1842018980395655174),(1686,563003285440069692),(1687,1099010816069132484),(1688,69826371084375),(1689,77380587633871626241040558),(1690,972861642084778119),(1691,563017029805056045),(1692,5030592243528567713122289458528404),(1693,230282539526668469289428901894),(1694,563000534513369133),(1695,972878684850651272),(1696,9408961008054606168217),(1697,121504558719036),(1698,9002961468658854166676),(1699,954875284410507429),(1700,1139538264241643693),(1701,1148557009375518910),(1702,76171181631383852504711209),(1703,9335119953376042066052),(1704,490949539357368390),(1705,631423777755100336306609701014),(1706,9408961008055076266168),(1707,572025879535558743),(1708,828746454143238280),(1709,563003285574426644),(1710,123616244115806031270027268),(1711,6678482547142590365841),(1712,5111771407403501696451492009246856),(1713,1148557007965257824),(1714,131406002446470),(1715,609136625549358436973200851078),(1716,633902377326325248144136011856),(1717,9445872513900345131213),(1718,1148557009979580604),(1719,81917643235364),(1720,4169428084752130580505),(1721,9187541525227841986773),(1722,9261364524271848161428),(1723,7674633757517434462344),(1724,1153060609002741948),(1725,9445746396616225054880),(1726,572011034853392434),(1727,12839492372788973043793),(1728,572010485164728345),(1729,4685909891720273322016),(1730,1148554810352263352),(1731,136905037242437),(1732,9187541525218714075156),(1733,9335174030110970511548),(1734,77380587593332632860598448),(1735,8302025743299115630740),(1736,9408979023553500029150),(1737,140754468692149),(1738,121510263562405),(1739,73753182904654543762129093),(1740,626472924513770032804056957112),(1741,56630687506451),(1742,5192910944804581875748044407046296),(1743,495453140528414807),(1744,1324083581899038729),(1745,423386199231766547),(1746,118207768879236),(1747,17115717215089039464917264092310323204),(1748,4649011904371877331020),(1749,9408839397120100843670),(1750,563017029335531597),(1751,1918569481602930360324),(1752,41210611658986026595257867047145750676),(1753,1315079681783144452),(1754,77078245480481981489201327),(1755,9408979025203304448222),(1756,563003286044188752),(1757,9335178535360133865660),(1758,9408852905719624155286),(1759,9445818456959444689056),(1760,508963937866604583),(1761,1139534415213011140),(1762,307043285955930541509908742220),(1763,68727664771117),(1764,38386900045993434027507756),(1765,1013429776953213073),(1766,123709689569425),(1767,1022438075987951764),(1768,53332622811168),(1769,9445818463007428714545),(1770,29319771904421380357472300),(1771,9187577554574280949862),(1772,18135842874295424141901830),(1773,191870819483724),(1774,37480131907821365780660300),(1775,21103766337813157110295239067227537412),(1776,2140029502325107515398),(1777,1148557009912447198),(1778,1121527163998158972),(1779,508967238012510256),(1780,65288783422205408773849223),(1781,136905774579814),(1782,468427693399597124),(1783,8560118009301034123397),(1784,1067474069577007252),(1785,71939646596761015184359593),(1786,67103352950413652806238343),(1787,3542193746401240399948),(1788,67103352950438941372235908),(1789,4686022496006420889679),(1790,1416238894022355760018240839029989856965394453),(1791,69824827506767),(1792,37480242588286357860892692),(1793,8560329705974398263431),(1795,1783478785128718412),(1796,13503521126143398363185),(1797,8744770122914773704864),(1798,27203967239140392348729348),(1799,572025878663061566),(1800,117661570228361),(1801,140203907670182),(1802,9076870068535266394247),(1803,459421593857802316),(1804,609138438938087858917432672390),(1805,382835107062530056),(1806,309519165997544756920166334510),(1807,495453140528324659),(1808,468430991934488644),(1809,9445881521099197178046),(1810,1071984270166507591),(1811,116561924366485),(1812,1787996129121157170),(1813,6789163015433339715717),(1814,95668787273879),(1815,9371945897974813687943),(1816,9445746397715535364256),(1817,9187491977934352736390),(1818,51683154124870),(1819,68723637919792),(1820,224854221955118),(1821,53330475089945),(1822,68723033800724),(1823,562979093835227141),(1824,161082346160172),(1825,68726725238869),(1826,98410317652004),(1827,999917878962077849),(1828,468400752277356569),(1829,3136185196506557620230),(1830,67623992074276),(1831,279808000370424894123485380652),(1832,69827377856572),(1833,572019281593294880),(1834,495453140528382039),(1835,572019281593335895),(1836,382843355748802585),(1837,69823768117495883099472025),(1838,53330340872217),(1839,126457663250575),(1840,62126568210473),(1842,810742502202318997),(1843,563003286044237904),(1844,222852783928994738480156295172),(1845,68723436593188),(1846,572024229798330447),(1847,572024229798355023),(1848,3099395315889243996164),(1849,8302025743299115614368),(1850,1013428127954239648),(1851,200664764760108),(1852,3173078699497383575556),(1853,468427692728123400),(1854,2271751207637107473953484406128649),(1855,8523726907),(1856,468418346275381273),(1857,3837206520499544596488),(1858,68726725271643),(1859,3468402264857574121497),(1860,15053106176229332729888),(1861,68726724976693),(1862,27203708975711765798461486),(1863,1071983718196125862),(1864,62126568210477),(1865,68727060545581),(1866,508967238012370989),(1867,314474250221097398578958753868),(1868,4169459613798215843917),(1869,4575224926977527496773),(1870,436895898468458528),(1871,2555863417153823449613248563380300),(1872,37480869840641306955325488),(1873,4612235519711716900941),(1874,57180980633668),(1875,108308875436111),(1876,222109872152620),(1877,563017029469773901),(1879,2213848004916915896326),(1880,572008833816616993),(1881,120960776315013),(1882,5030592243528567699616438848528534),(1883,554003234286264358),(1884,468418346409598993),(1885,468430992672546863),(1886,563017030140862524),(1887,74357719596934553157288071),(1888,74357129229057799958372487),(1889,121502545084448),(1890,1139540463667921060),(1891,614085967227608346375012548743),(1892,14647097629632178044934),(1893,391835709247488007),(1894,3837197513300155637768),(1895,508963938873499696),(1896,62126567923729),(1897,140204712886384),(1898,140202497507440),(1899,468412297619251205),(1901,20771175325707727691258799827561127942),(1902,9408979023552627589310),(1903,3320805793169309999122),(1904,123616465476733266517180420),(1906,441403896880578610),(1907,572025878461669447),(1908,572025877991931983),(1909,123710025187532),(1910,307038147467718293178493861892),(1911,1567320846489067599),(1912,1148550411231920273),(1913,68725584339004),(1914,88859885123832280323784710),(1915,3579096240098713477140),(1916,633900261816965561004399952024),(1918,310765968152494085),(1920,53332488618009),(1921,139104395993269),(1922,69277554966580),(1923,391859898503315476),(1926,508966138500743209),(1928,9261310487124506099878),(1929,15053115190025522962517),(1930,508966138500743185),(1931,1153061709319823535),(1932,42374172999981008267325882664245002392),(1933,1130537662728175812),(1934,19663732835),(1935,77380587593326033843429396),(1937,27204041017110589323141126),(1938,722988416932649641539545645060),(1939,5922721114836959459402475278508036),(1941,222855504344233872805989597190),(1942,2555890648509735859637897698648070),(1943,468400752277233669),(1944,1153060607592743024),(1945,141304223629408),(1946,76473450434699698895233044),(1947,319768769226489860),(1948,1783487578738401321),(1949,29140078370836),(1950,1148550411701772486),(1951,7305658333200229924999),(1952,4021858607171692167176),(1953,314474250221092894978391728190),(1954,906210194089666828644727259214),(1955,232759024658543926704322306069),(1956,563000536124137532),(1957,69825297096763),(1958,140203907670214),(1959,37480242601799905857560645),(1961,1315111018065862660),(1962,1639378441399410732),(1963,1783494178157273166),(1966,108099036849946628),(1967,468418346409451527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598879,get4 s2598879 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598879 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c046ae83c50771 0x23c422384630036 0x2ec5cb88529233 0x118c1b488f101a6) (w 0x4a41d74941888e 0x36a41f883ed091a 0x23c441f8237088e 0x7643568a06972f)) (q (w 0x3a1477985e7064e 0xda447880d3172e 0x250c0f4844708c6 0xdac4a082cd0176) (w 0x32e24a0c44708c6 0x250443f4a078baa 0x167c2ea88789283 0x36a41f883f70b22))) (q (q (w 0x19cc33782d70392 0xcc42f386f71de6 0x2ec4298861189a 0x25042318369046e) (w 0x25042318c41088e 0xcbc3d54237888e 0x8dc43f49418652 0x211406f8866846f)) (q (w 0x2fee72686f6972f 0x34cc620c5110781 0x3644584862f0c5a 0x313639e86df0d6e) (w 0x246629385231231 0x319e2ef85f30b21 0x220448c8967046d 0xd0c6274919907e)))) (q (q (q (w 0x8dc47880d319d6 0x18d40d249199232 0x8fc35b83510e66 0xd4c6214e0595fe) (w 0x212406f886a9887 0x3ab648c89229cc7 0x36d635b83531b69 0x57411f8089001d)) (q (w 0x2260c6818702be 0x1fc0ae8ec7001d 0x3b1e0da818d030e 0x126276cc3531395) (w 0x117c25d81511dbe 0x1dc35e84470902 0x118c069842b1052 0x156436f844708ca))) (q (q (w 0x6d405d88530a46 0x1a243c444998d4a 0x17cc2ef85330b1a 0x1a9424c887b0e76) (w 0x2ec429886101b2 0x118c1b484650a42 0x246475686df088e 0x29941e04499846e)) (q (w 0x10c430488db1233 0x179c2ff88290c8a 0x1a9467b8707054e 0x14542bc84151e62) (w 0x148443b873d0386 0x8dc36f8ead024a 0x310c70242378932 0x8de11b88808933))))) (q (q (q (q (w 0x3572482c9cb1209 0x342441f8cf781ba 0x214a6aec2370a4e 0x34c1a18e05989e) (w 0x13bc05d8d5d10fe 0x3bdc41f4d5d846e 0x9f4023801e9d5b 0x1fc1a98a130346)) (q (w 0x230c0188a5702e6 0x464007807503ae 0x3dc0da8db1022a 0x381200fc85d05f2) (w 0x3ab400f834301ee 0x117c6ae846706d2 0x2ec35e84470902 0x8dc27785590a42))) (q (q (w 0x20a404383c0803f 0x131c7528da8808f 0x5ce11b846109e6 0x22e007808b0781) (w 0x23411f8353158d 0x5740b0808b0782 0x22e0c3818d02be 0x21ec41482a71d9d)) (q (w 0x310c0d287430132 0xe52046c52106a6 0x1754112821f0126 0x16444148595159e) (w 0x179c15386ad03b2 0x3c6443d86451d9e 0x22c0778101001e 0x21dc0dc808d14ae)))) (q (q (q (w 0xfb41f485210d7a 0x5cc233836907ee 0x36a41f88d1d0216 0x1394223848108be) (w 0x8dc27981e9098e 0x22e00f896710fe 0xfb424689e1075d 0x3dc2798da907e2)) (q (w 0x131c223896710fe 0x6f405d8943046e 0x7e00f808b10ee 0x22e35681d9140d) (w 0x2aa046c2a71d41 0x6544e581738556 0x89603f8185031a 0x241213ec0990155))) (q (q (w 0x1a9448d43958e7a 0x7e00f88609187 0x241611b84ef10ed 0x278615682b3047d) (w 0x7c16687d51d59 0x358c1ae8ea09427 0x5c00e813305be 0x119c45184e51dda)) (q (w 0x284c4228b97088e 0x241400f82cd046e 0x2264e580889427 0x42c2158adf1051) (w 0x21e41c4848d0d4a 0x1b7c76980891b6a 0xcc223887f036a 0xc2413a834e958f)))))) (q (q (q (q (q (w 0xa9c53783670c96 0x34c5638d2a9abb 0x241450985271a12 0x148411b84e5003e) (w 0xb6415f834e958f 0x183c763832706c6 0x1af4240845f1b8a 0x1dc11b84c709ca)) (q (w 0x8fa6b1c0bb10a6 0x61c0428db182be 0x36d4702c9cb031a 0x1b7c0da8d6310f2) (w 0x2b1c76a8d5d1052 0x241443f852109ca 0x13b42ad855d0f82 0x7c50985271a12))) (q (q (w 0xac40554ac7846e 0x57c0b68353047e 0x464049819f034a 0x2b1c07480f5001e) (w 0x3b546ae882900ee 0x15742ad84e50a42 0x2ec42981b50f82 0x284c2938d09120a)) (q (w 0x73a482c877046e 0x1bd43ab824d0f1a 0xb6416f8673003a 0x37c087810d1cb2) (w 0x347441f8a138176 0x131c6d483f10662 0x13cc4828559003e 0x7cc13b4ac7846e)))) (q (q (q (w 0xd6419787990ec6 0x1f9415f859f06ba 0xb7c1f883f907ee 0x13e409982db0ff6) (w 0x5c00e80010f6e 0x37c2338eed0796 0x2ec2238ac7107e 0x156400f8237098e)) (q (w 0x118475241f3920a 0x119c7af8d3a84ef 0xfc41f6848d04ee 0x156426384471b52) (w 0x13cc48281f3024a 0x7e00f8331046e 0xa7c4058f550c89 0x1edc75087e907ee))) (q (q (w 0x13941e58f3109f2 0x21e213bc87f098e 0xea41c083951a22 0x1cf42bc841504ee) (w 0x1394290801f10fe 0x24140f981bd0ab2 0x1d7200fc881046e 0x158c00d803d1d0e)) (q (w 0x23c405c84630912 0x119a0f9c447118e 0x111c67b8c211dfa 0x15941f58d08846f) (w 0x122441f81af046e 0x7c22381f3118e 0xfe6204872c84ef 0x3cb23ccc1a91a71))))) (q (q (q (q (w 0x1bf443d490589de 0x3ad439d81a90382 0x156435e8481122e 0x42c22f88610dbe) (w 0x248237ec87f10a6 0x97c4e5872b0132 0x142395c1b5030e 0x1bf2563c1f7013e)) (q (w 0x231c0f984e509de 0x9de05d8277003e 0x241237ec1b1145d 0x111c24488c7007a) (w 0x7ce00f81f304ee 0x231a13bc2590e19 0x57412f49058216 0x28be4b3887e84bf))) (q (q (w 0x23c4069820b03d1 0x28bc223846306d2 0xa5c76d420b83e6 0x191432587dd0bd6) (w 0x369c1dc83eb07e6 0xf406e8c210eca 0x231c08684470912 0x33dc76f846699ef)) (q (w 0x231c41f887b021a 0x3be269cc4470912 0x35763a184810a8e 0x117c27984eb1a72) (w 0x21dc51784e50d7a 0x21840f9801f0416 0x3b7c36a84d28417 0x3743af878502b2)))) (q (q (q (w 0xf42328463167e 0x20fc08684470912 0x3cac2334d39918e 0x13ac6ae887b19ee) (w 0x117c69c84e509e6 0x111c244803d0d7a 0x28bc463883f021a 0x1af4105830510ee)) (q (w 0xec2105c1f3003e 0x17542d64a2f882a 0x2b4452b86b70c5e 0xe040ec8c4f10f2) (w 0x3dc05d885306f6 0x3a67bc0bb1286 0x34e603780750b6a 0x21842238cf70911))) (q (q (w 0x15342aa83c099ef 0x1cf43a188b09abb 0x7c67b820a9ac7 0x205640a84888417) (w 0x21da509c3311425 0x49472541f383e6 0x119c1608ede99ef 0x369e779844705b2)) (q (w 0x369a67bc33119ee 0xf41988a131c96 0x150c29c89de9b4f 0xf406f8e4a9d0f) (w 0x231c2238ea58912 0x230a756c20b003e 0x120477c48c3864e 0x21fc2a3873d0d7a))))))) (q (q (q (q (q (q (w 0x13942448da708be 0x3ab4463844708ca 0x369e00f820b03e6 0x199267bc03d19ed) (w 0x3ad62ec86210566 0x21fc27288c31a75 0x119c232803d024a 0x231c2448cf7088e)) (q (w 0x3ab40f98da7003e 0x342200fc20b088e 0x7ce0d78563046e 0x2202105c60f0c95) (w 0x34e40a7401f803e 0x272c55d823e846f 0x33de2f98d1a9187 0x374461083eb0771))) (q (q (w 0x49c06e8565162e 0x30c0074d398a52 0x26de19389b69b4f 0x1bc6554ead8b1e) (w 0x97e08a825e9957 0x3832763c1bd0a2a 0x14a443b4e0d86da 0x3743b44ed3803e)) (q (w 0xe0c7838ed581ae 0x111c2468f13107e 0x372c4144edb803e 0xf1c0b083b100c6) (w 0x118c2ba81870786 0x6e428a83430772 0x111c06b8ed51dbe 0x20fc297852d0a42)))) (q (q (q (w 0x120425f8383003e 0x21fc783845f0d7a 0x3b6c223848d107e 0x38342334dcb9da6) (w 0x111c7898ed51db7 0x43400f852f0a5a 0xaf438a4ee3821e 0x76407182f50c8a)) (q (w 0x1aa423183cf078e 0x1d941dc8e0d10fe 0x20fc06e8ed50686 0x315c47840e390fe) (w 0x4340878ee301c6 0x14a46758447107e 0x3b4c00f852f0a5a 0x2b4475640e39b96))) (q (q (w 0x3c1a38ac6ad05da 0x1edc069883f1dc6 0x14b447883cb0a52 0x111c06984670a5e) (w 0x1c6a071c0e3003e 0x175438a4c578c26 0x111c56c887903b2 0x42c11b471585f2)) (q (w 0x7c36981b50e2a 0x8de0718ceb05f2 0x1b7617c86dd10fd 0xe0c24680350759) (w 0x1b7636e8cea8e2b 0x20a211bc23701c6 0x17541164dcb8852 0x3dc11b4ead83f6))))) (q (q (q (q (w 0x3d5c5b840e381c6 0x2314088834d0ef2 0x122401e8b4b0da6 0x44600f88c7088e) (w 0x37fc46380b90dba 0x38c092801f088e 0x1b761e383b0846f 0xbe40a78cab13d9)) (q (w 0x42c3ae80b7037a 0x2de01e8877024a 0x2dc2ac87990ac9 0x8dc233836d0736) (w 0x122435e848108be 0x38c463810b088e 0x2de07b8ceb05f2 0x13ac1dc80dd1841))) (q (q (w 0x118c3698eab0222 0x231c22384670172 0x2ae40234111803e 0x15f42ba8f330a8a) (w 0x61c0c6841502c2 0x4a40dc83430762 0x12fc41f887710fe 0x34c22f86bd0902)) (q (w 0x111c23184e508ce 0x231c41f81f30222 0x11e00f84471bfe 0x308416187d91af9) (w 0x11c086836d1dbe 0xf45a58381107e 0x38c46384470912 0x32e2023c0b7003e)))) (q (q (q (w 0x11c43040b783b2 0x1d240468848808f 0x15dc42683b100d2 0x6e427983c70eda) (w 0x3845cb80070eb6 0x1c5423380df01b2 0x11c16680bb088e 0x7c29685290a42)) (q (w 0x1af424084bf09ca 0x7ec04440e388be 0x1944221408983f2 0x21ec2bc85d91a36) (w 0x22404688771e66 0x1db41bd887900d2 0x123456c887f0762 0x392c27983c70eb6))) (q (q (w 0x1c06980d901c2 0x2ec223871508ce 0x13942968521008e 0x14a443b81bd024a) (w 0x111c231801f01c6 0x2360698d58800f 0xd82071c24d05ad 0xc7c754871b0c7e)) (q (w 0x44636983310dea 0x7ce38d8e0906c1 0x1d2411bc42f0af1 0x2ec00388528587) (w 0x1bd412681ce800f 0xd82328c33105be 0x14b474d476d966a 0x1de600f85290a5e)))))) (q (q (q (q (q (w 0x1b4c05d836d0ca1 0x11c00f8f130f2e 0x19ea328c00708c2 0x34dc168832d1bfa) (w 0x3aac328897b11e2 0x14b402384470da6 0x3a5a328c01f0a5e 0x1c29686510796)) (q (w 0x21ea3ccc01f0a52 0xc4633807f1b96 0xd403a81db075e 0x3b7c019848d001e) (w 0x14bc29684471c1a 0x3b1c06c800706d2 0x23c40698521008e 0x21dc328887f0f32))) (q (q (w 0x73a3ccc01f0a52 0x1bd416f824d003a 0x184c32349ed8662 0x1edc5098f0696e3) (w 0x20fc3ea8c1f0796 0x11c16684470f32 0x7c297852d0a52 0x272c0c64799800e)) (q (w 0x2094375807f0132 0x15e43a4885b0852 0x3c01a83af082a 0x383476f8033091a) (w 0x34c06c85151d8e 0x194442e877908ca 0x1e640f48857037a 0x14a4296852f000e)))) (q (q (q (w 0x7c05d84470a42 0x1d7c7ab4007808e 0x119c23180d901c2 0x3d5c3c889ec83d3) (w 0xfcc0f486d308c2 0x111c244803d1556 0x36407089a883d3 0x25ec2328d371e96)) (q (w 0x2aac01e827503d2 0x1b4c46288c70912 0x11c00f80bb088e 0x3a9423341e9800e) (w 0x1c0238447118e 0xcbc16084ce8ca3 0xd3436c8d3b0eba 0xf2c2238f431e9e))) (q (q (w 0xe041b68b4b007a 0x17cc3528f1a899f 0x34c23bccc550bbe 0x3d3c1a68c2116de) (w 0xdb41e58f43099e 0x93432647998702 0x166c1ac835b05be 0x133c3cc810d0266)) (q (w 0xe6c6ff839f1e86 0xf2c230801f06da 0x231c2238489007a 0x1564267c047000e) (w 0xb6a2cdc65103d2 0x1e5c19782c1039e 0x133c6848d3b0eba 0xf423080470176))))) (q (q (q (q (w 0x7c6ff836d118e 0x7a400384470912 0x3a00fc1250ca2 0x139c76f40bb9bd2) (w 0x434244859b10ee 0x194400f883f118e 0x231a00fc007088e 0x119460f80071e8e)) (q (w 0x1e023801f088e 0xb6400fc24b039d 0xf1c1d4404785b6 0x176c6b385b283d3) (w 0x1a7c2f08d548497 0x70c25c8152899f 0x231c69c84888b37 0x14845724651888e))) (q (q (w 0x1ede27288f08f33 0x8ba42ec7470979 0x176c60249a99c22 0x284e0ea89c493db) (w 0xf02572c6250b5d 0x6c45264c1f8a06 0x32e61568230949b 0xf02161c5450585)) (q (w 0xda452e4ceb8a9a 0x2ca60368b289a73 0x34ee2f985df0b1d 0x8fa55bc343156d) (w 0x9ec0d24d598c02 0x35f64e2823e9acf 0x35f26e5c00710f9 0x9e44d98d19159e)))) (q (q (q (w 0x1b3268cc22d0462 0x32e26bec5e30e96 0x18bc5e54cb98bc6 0x1bc0074de98bb6) (w 0x163a704c0751bfb 0x295c1764e11948e 0x8b413c8e4b81ee 0x7642da8e090462)) (q (w 0x381a74bcdcb0bc2 0x12e44884e9b8ebe 0x2b44381858e9223 0x76468c4ea585da) (w 0x8a2704ce091a33 0x299a763c1f90556 0x1d143664a678bc6 0x176c6eb4ed38bc6))) (q (q (w 0x1acc6684edf90f2 0x196c524858e99a3 0x1a8c2c180b713da 0x181a05bc1d90bc2) (w 0x1a3413083df14ce 0xbcc17685930b1e 0x7642f086a315a2 0x163c0168a468cb7)) (q (w 0x182c6cf4a478b26 0x21e4440887b1493 0x291c344857f14ce 0x178435184cf0cb6) (w 0x2de22f80b703b2 0x1a243468a4705e5 0x12f43a380b68cb7 0x76432d86cb12a6)))))))) (q (q (q (q (q (q (q (w 0x1a8c240845f0bc2 0x8fa05bce971b96 0xbc417682c503a6 0x2ca61588b289d2f) (w 0xf0270ec5e91c39 0x3bb62818ee38a26 0x16b277bc44708c5 0x92c1cb81f90c6e)) (q (w 0x2dc4304ef98d66 0x31c625c8c70816f 0x1a744a74efb8e8e 0x18c0d58130929f) (w 0x3bfe31987369dfb 0x1c05b82fb10f9 0x1ac43a086c4816f 0x3c1e1bc89ac9e03))) (q (q (w 0x163c1ea81db06f1 0x1784383868f1462 0x160c63f4f098d3e 0x10dc21889ad0d1e) (w 0xe52785c7410d3e 0x32821cac5150512 0x3c4e3a38f0f8a2a 0x2bfa05bc0b710c1)) (q (w 0x12e46be4b919722 0x76432d89529afb 0x177c7044f198bc2 0x1adc6c84e098b6a) (w 0x160c69d4f1b8c5a 0x382617c8e089e43 0x3c6635182fb1e31 0x3ca611f8a4115c9)))) (q (q (q (w 0x1db2795c68f0dc6 0x273448f476d869a 0xa5c5b84f2d8662 0x3cc6304844296e3) (w 0x39627a1c36917bd 0xe5a7a3c52f1c1a 0x18d439b4f4b8c5a 0x5740074f4f834a)) (q (w 0x1fc63af87f09ea3 0x46408a898d001d 0x25260dc89490972 0x163c1ef8df10c0d) (w 0x160c4c6ca470b26 0x2b6416f88790392 0x20fc3ea8a4f09ca 0x111c22f81b91292))) (q (q (w 0xcc434f85e1059a 0x252605b80070216 0x2ea7acc01d12bd 0x166c0e180e901ea) (w 0x124205dc4b905fe 0xb7c43c81c90b06 0xcc42238ad90b37 0xcc47a38a3e9eb7)) (q (w 0x166c52784eb0da6 0x1f547ad810d021e 0xcc41668447107e 0x2ec43d859b816e) (w 0x2524440869f0bc2 0x2ee6e5874b0e82 0x21fa4a4c66f1b3d 0xe0445440bb8176))))) (q (q (q (q (w 0x42c246837b1e7a 0x20d2454c5df088e 0x54403b8f47949a 0x120422f84bb036a) (w 0x69c06980071142 0xcc4277884b1152 0x1d54450874f14a6 0x2ec05b8007116a)) (q (w 0x22a6277898a8977 0xde1d680370b45 0x38aa45ac3691a59 0x14c5064f5b836a) (w 0x3d8605d8876941b 0x32e432b8c1d0409 0x1d40ed8231045a 0x1d4408c8115001e))) (q (q (w 0x81232bc2ff0bc2 0x8c4116820584f2 0x32e40ed800e9973 0x23ea65cc119022a) (w 0x32e42c18d6103b6 0x1ac439f86cb027e 0x178405d82ff0cae 0x20fc7b084bb0d3e)) (q (w 0x2ee05b8f6114a6 0x20a232bc8a91101 0x23c40698c7b0d7e 0xbfc43d842509de) (w 0x20fc05b86570e7e 0x2dc7b08a530176 0x63205dc87f0976 0x13ac49844bb996e)))) (q (q (q (w 0x17844c246bf89e6 0x32e673b85ee930b 0x28da482c5291209 0x6ac4744a3786a2) (w 0x19f4344849091d3 0x39de21a857c9ac3 0x35826bec2ff1af9 0xcc434f8a670196)) (q (w 0x372c06f85e3088e 0x14bc76d40cb816e 0x2b646cd8489021e 0x2dc06f84470702) (w 0xdec5ec4a6789d6 0x2b9412585b31c5e 0x86435985e30902 0x299c43c85830922))) (q (q (w 0x178c2238a4f0d3e 0x20fc06580b701be 0x32e4408dcb1afa 0x211c248c37b1e79) (w 0x2f12533cad9091a 0x3ad45e2c009004a 0x14cc0ea85f706f2 0x310c51b8aff13c2)) (q (w 0x2f640858a6697b3 0x36fc35885e308be 0x2ec6e58d7d088e 0x21e2533c0cb0a8e) (w 0x111c56c848d0922 0x14cc1b48e588923 0x12440858c4315fe 0x372c35885e30a8e)))))) (q (q (q (q (q (w 0x2dc19880b70176 0x21fc0dc80cb14ce 0x2ec17f8c708197 0x3282248c83f1b96) (w 0x5840c24a678a8e 0xde40148dcd005a 0x23a44148f0b086e 0x22042a381b90af2)) (q (w 0x1a7c527859b09ca 0x2ec22f887b0bc2 0x2dc19881251b96 0x32e43f84910196) (w 0x124635885e113f1 0x20fc32b859b85fe 0x213c2f08ca48caf 0x195c43b4bd9897a))) (q (q (w 0x2ee05b80bb1b96 0x2ec32bca5310ed 0x2ee43f80cb016e 0x32e43c8d851101) (w 0x3cc2125c6b30495 0x6c41064c7186f6 0x329636c8a3e841b 0x6c45374d618a5a)) (q (w 0xac4155823e9d6b 0x4342238eda9e17 0x14bc2968e009db7 0x3b6e0878eda9e63) (w 0x34ca620c5011881 0x272c48d47b78f6e 0x18cc48c491b8a2a 0x272c3d2823e9233)))) (q (q (q (w 0x3cf63528c43146e 0xcf44e589e119c9 0x2e2c4f08ce099cb 0x2e2e2ef85f319ca) (w 0x372c05d874710ed 0x372c2948a5899c3 0xeba672cce10176 0x33944634f61884e)) (q (w 0x23ec07a8224918f 0x2684414422580ee 0x42c2128ce518f6 0x26866708dcb05fe) (w 0x307453d83911a2d 0x51c00781fb045e 0x3b7c2ed89a101d2 0xbfc7ad8c1110f2))) (q (q (w 0x1a74223887b107e 0x2ec6e587450e72 0x2204463810b19c2 0x231e6e580bb0e72) (w 0x372a4d0c369140d 0x6bc4f180bb14ee 0x231e6708ce5118e 0x21dc41f8d7d10f5)) (q (w 0x372c05b80df0a52 0x281c30589fc940f 0xbfc4f688790702 0x2ec6e5869d118e) (w 0x31ee1538a8494ef 0x23425c8077105e 0x21e453b810b02a6 0x1a7417f81b513da))))) (q (q (q (q (w 0x34c46380bb1b96 0xb343ea8a070a52 0x27b443c408d816e 0x1f5434e8a0785fe) (w 0x2ec16684471176 0x23405b88c71b96 0x1acc2ed86c4811b 0x120460884bd108e)) (q (w 0x139479a4a778ab2 0x3386233846506d2 0x2ec223887b10ee 0x11a05bc0b7011a) (w 0x314c4784ce58cee 0x178c34e86c70d0e 0x17cc5934c5390f6 0xbfc25e86c50d0e))) (q (q (w 0x117c43d85e318a6 0x231c34e84470902 0x156405d8dcb011a 0xbfc4f640b7816e) (w 0x314e1ae864c964f 0x1bb46bec4471c01 0x2ec046852d0a5e 0xa24026813a9c03)) (q (w 0x29ec2d7824b153e 0x305c2c985ff0432 0x111c240846706d2 0x1a744f685db0d66) (w 0x21dc09dc8790b06 0x2ec2238e011176 0x23438988c71b96 0x29da046c0b70c76)))) (q (q (q (w 0x372c34e845f140e 0x23460888c70176 0x2342948a25088e 0xbfc488408d816e) (w 0x34446208d32816f 0x21e436f8b090c5a 0x1bb444088771bca 0x246a503cdeb0d3a)) (q (w 0x21dc4408a7798da 0x2ec6e5808d0d3a 0x21dc2a38a069c03 0x166c41f4a079102) (w 0x1ac4662459b9102 0x166c09284bd1102 0x120422f8e010ab2 0x231c05d8dcb0d3a))) (q (q (w 0x272c385408d811a 0x229405b884e8177 0x166e48d8b96816f 0xbfc6a089ed1139) (w 0x166e636859a918f 0x313468885011a65 0x151c4f6c6df1612 0x231c4238845189b)) (q (w 0x231e34e8deb016e 0x2c9e4278b271159 0x2272494c0cd1251 0xffc2bc4c6d9536) (w 0x1241cb4cc5880e 0x103420883549a83 0x155c53d4dcb8c62 0x18dc14282890516))))))) (q (q (q (q (q (q (w 0x3b7e60288789c03 0x2c227adc42715ad 0x1cbe36f872f081a 0xbb463c86930b0d) (w 0x304443345878d3a 0x372c7004c7990d2 0x35966b28ba89c03 0x3bd410a879d1e71)) (q (w 0x3d962ff87069ec7 0x19427b3c0671c35 0x1e9457f46518a52 0x1e9658483531366) (w 0x13943808d8708c5 0x366634e8d989b0f 0x164a7b4c09f047d 0x353e352858d1a9e))) (q (q (w 0x3272025c04b0b65 0x18bc2d74c9d8d4a 0x1ab40ec8f209ed7 0x8fc5208f6a9e43) (w 0x14243854f6b8d6e 0x3dbe2fd823e9edb 0x288a7b8c351047d 0x59c2714f73855e)) (q (w 0x160c6cb8c1682cf 0x9642c74d978bba 0x1a1c3448abf151a 0x17743a285f30d4a) (w 0x1b84284870e9eeb 0x24860ae89209eef 0x155a485c3511215 0x17746c54f798502)))) (q (q (q (w 0x198c200819e9b17 0x272c1e0862b0146 0x5040bb851d0a12 0x2bac36283010296) (w 0x17744c88f751b16 0x117c34e87450be6 0x1744606417790fa 0x98e13181828a13)) (q (w 0x4ca331c5450ae5 0x2502030c0610356 0x1b8c6ac4c0d8eca 0x18044e58b9a9ab3) (w 0x30a41a98f7595fe 0x35aa7bec6b11ef7 0x16fc5714d6b8bfe 0x3e061a687fe9eff))) (q (q (w 0x23ec7c1ce011839 0x3e1e1e48b149f0b 0x18243058c1d10f1 0x3e2e02a81309f13) (w 0x21247c6c1af16ad 0x35ac6758f3c9f1f 0x253c0a581410c5a 0x1a742e98c7d183a)) (q (w 0x22ec4534c7d8dbe 0x22cc7c78c7d1e7b 0x335460e4f8f888e 0x29e27c8c4250b96) (w 0x37ac4568b9b1db2 0x192c2f386091826 0x10941518f910c9a 0x22ca76ccf8f0b96))))) (q (q (q (q (w 0x111c7318f3d18fa 0x2e6e4da8b9a98fb 0xd4c614872f19d5 0x1b7c6b58b9b1396) (w 0x3e446098deb115a 0x31f42e584250546 0x22ca63ec69d1db2 0x36da675c5211efa)) (q (w 0x22043588cd599aa 0x33ac21285cb0a42 0x272c7b64c7d98fa 0x18b43178ceb8782) (w 0x1b7c34e8c1d1ad6 0x3db615f89309db3 0x111c76c88bb10b1 0x3b642908f7a9db3))) (q (q (w 0x31f663e885f0d62 0x174c25c83011809 0x229476cc69d1916 0x35ac6754f7b98fa) (w 0x18bc31686df0d3a 0x33ae2e985831796 0x35643864f7b9ef6 0x1eda6acc9cb0e16)) (q (w 0x14846db8c290512 0x1a7444e83810912 0x1ede22386b10dbe 0x299a53bc69d14ed) (w 0x246a614c5150972 0x29dc3db4f7d8512 0x31fc3198f748f6f 0x227445d85211b6e)))) (q (q (q (w 0x18ce35886df088e 0x30a4319869d0b35 0x3dec44087b70c66 0x12f4645459b98fa) (w 0x5040a58f828c67 0x120464585d3180a 0x117c31987b78e26 0x21e2602c69d0902)) (q (w 0x301660284471822 0x22ea614cf8719a5 0x21da63ec89d1e62 0x353a602c59b180a) (w 0x3b646024db786f2 0x180413b89c49e63 0x27162968eda84ef 0x111c76dc8bb10f1))) (q (q (w 0x14bc2968d7c9eeb 0x35f62ac86ed1eea 0x70c2bb85211db5 0x30147988d7c9db7) (w 0x117c3194c058b36 0x102c7bc46338902 0x16b4027839703fe 0x5040a58e010b5e)) (q (w 0x174c2c187b718da 0x166438984811916 0x166c34e86330d66 0x227c60888a68c67) (w 0xe0c4cd47b7888e 0x139c1fe83b91a56 0x21dc2238e5709da 0x166c31987b718db)))))) (q (q (q (q (q (w 0x35f676c8633980a 0x15e4700c41519a5 0x22ec29081b91caf 0x211c2e585150c16) (w 0x3b6606f84471cc6 0x12e422385151db5 0x30143198d7d1db2 0x28522cdc8530b36)) (q (w 0x24147c1463380b2 0x227c482c481036a 0x227c7c68849142b 0x227c29484471e7a) (w 0x398c50a87b6980b 0x296439c8747180a 0x3aa41b047b78b36 0x30162e58de6942b))) (q (q (w 0x1f4c50a4d7d8546 0x18443e989411e76 0x13b42738d7d0c26 0x4ca50ac2a311e2) (w 0x1c04013802b18ee 0x305c2c98d4f0e06 0x1a74033846706d2 0x36226a7c5830ba6)) (q (w 0x172c22386470bce 0xa041aa4d898546 0x101c0da85571cc7 0xe5c246810b0816) (w 0x16b42d7837b009e 0x353c4228d890c12 0x120435985d30b06 0x1d1c52c8a150e72)))) (q (q (q (w 0x111c50a8c7d088e 0x31b452c87470dda 0x166c3a38a590f6e 0x215c482885e8f6f) (w 0x285614b8940920b 0x20ec608890510b1 0x1ce442f8447144e 0x216c2cd874710ae)) (q (w 0x272c5cd459b8f6e 0x1ede1518c1d0c5e 0x172c40a852119a9 0x205621288710d62) (w 0x109443885cb0f6d 0x1ede223886b102a 0x21c43db8a7710cd 0x1ede0bb859b10a2))) (q (q (w 0x307440ac6091bcd 0x172c2ac8c790546 0x3562482c44710d6 0x12e41804a598a2a) (w 0x1a742e98c8b0d8e 0x214448288670e8e 0x395a53bc6b30b36 0x2a1441381bf0a2a)) (q (w 0x207c43488bb0a42 0x2414433874714ee 0x21442e582a30f6e 0x5dc223859b10d6) (w 0x166e3068e4e82ef 0xb5a3dbc08707cd 0x3d44e4481f8396 0x27260bb887c920b))))) (q (q (q (q (w 0x33e06784df08b9 0x1eaa22ec0590425 0xa2c70c44df8396 0x36aa04fc0a3013e) (w 0x1cf45b240a38a92 0x2a163568c0694ef 0x39d25b2c7491b19 0x1a9469d4b9b8372)) (q (w 0x31b63528d6a980f 0x2b8a5b3c55316cd 0x1a946ac45bb8b76 0x29663528a5895c7) (w 0x372a63cc5411cb5 0x19f432d4c7d8c5a 0x322e2ee8d988cb7 0x27b204fc283013d))) (q (q (w 0xe0c79142838d6e 0x8960db822493db 0x24d635483431269 0xbb4354851b1811) (w 0x1b32604c343020a 0x12cc34584750b0a 0x292c343850d0e0e 0x2ca2525c7470d3a)) (q (w 0x12bc63c4b29836e 0x97e074825e98f3 0x34ca141c73d0505 0x1ef266acb091a22) (w 0x322a688c34301ee 0x1e92575caeb0d12 0x2ebc4784c8b8a42 0x5dc44087390dbe)))) (q (q (q (w 0x2ebe22f8aea91e3 0x28e443b4d3b85fa 0x21da6a7c0671e06 0xffc2d64d599f1a) (w 0xf042a286310af2 0x29640dc870d0bfe 0x160c1a18d930a2a 0x35ae3a386b30ba6)) (q (w 0x21e445d89c515b1 0x356443d83fd1ad6 0x3e124e2c4471a9e 0x12040da8ab703c6) (w 0x21dc29488bb10f2 0x20fc6a7c713088e 0x27141668983175e 0x20fc6888910975f))) (q (q (w 0x27141668983175e 0x269e02f89a6938b 0x2ebe2e585c5114d 0x5dc47889c510a5) (w 0x1c343718f6e91e3 0x33ea4e2c9cb0e16 0x281a53bca771882 0x156453b887b0b7a)) (q (w 0x2342dc86c5097a 0x117c44086b10e72 0x281e092869d0902 0x25aa688c2ff107d) (w 0x17cc2a387890ad6 0x231c2de884919f6 0x1ce43628bd90ab2 0xbfc42786b10dbe))))))))) (q (q (q (q (q (q (q (q (w 0x1e2634e848108be 0x3c0ed89a108cd 0x6d47c18119022a 0x37ac4568911016e) (w 0x213c57588b30b7a 0x117c0468789129e 0x281c34e84470902 0x2de47885e111e2)) (q (w 0x6ac3c4c0630265 0x3c24156866c918f 0x13943a285f3138a 0x14a451389eb10f6) (w 0x4ea488c69d08be 0x1d1c670887b0b7a 0x111c430891110ee 0x21ea09dc08d0e26))) (q (q (w 0x3b4c6eb89118b7a 0x178409d494f8d3a 0x119c1ce89bc8277 0x20fa4b5c44710ee) (w 0x253c4b589a18972 0x23409d8d110bc2 0x217205bc8f1016e 0x196c75286cb028e)) (q (w 0x1a7468c81d91e32 0x23c42f080b705f6 0x24a205bc48108be 0x2dc43e413b82c2) (w 0x51e1278646816f 0x68242ec9f10c3d 0x73416d48f182c2 0x20fc32888809253)))) (q (q (q (w 0x353a4a7c0b710ee 0x5dc4408d3b05fa 0x1cba4a7c87d129e 0x21ec1e082a31272) (w 0x1b7c6368d930d62 0x272441f81af0e72 0x24e64a789c919be 0x1ce435886a90f49)) (q (w 0x1b1c1a185868f4b 0x2dc069893905fa 0x1ce435889c90d52 0x322c2b14587929e) (w 0x20ec0d7891709ca 0x1ac44e486a90dbe 0x245e2c3894f0e72 0x21643d285211825))) (q (q (w 0x245c17e86c70ba6 0x1aa435887390b0e 0x3bfa2c3c94f1392 0x5423d2c55506a6) (w 0x161c43e491780e2 0x174c3168bca8b0f 0x161c43b49398b06 0xa8c2e582148b0f)) (q (w 0x260c429887b00ce 0x298434982f10392 0x14546378f030686 0x34c166869d0e8e) (w 0x25ae0dc8578929f 0x2da4dec4310af1 0x5de0bb8587129e 0xd522c3c8fb02a5))))) (q (q (q (q (w 0x5dc43e494f9ace 0x27263a28c8882ef 0x243634e86b11219 0x22ca4f8c7d5016d) (w 0x2c9c0468aeb0b7a 0xbfc092869d08be 0x8c2248c2ff0922 0x100c0ed86eb0576)) (q (w 0x284c208800f0c62 0x334409f81151df2 0x3e0c6558583183a 0x17842de81b5115a) (w 0x1d1452f88a5011a 0x1bb424084910e72 0xbfc34e80b701a6 0x21da15dc17713e2))) (q (q (w 0x1a742238edf1822 0x27c40bb82ff0bc2 0x32ac12542bb8576 0x160c6c381b50112) (w 0xbfc06984470902 0xaec05b817713e2 0xaec3a2891110f2 0xbfc77d8177011a)) (q (w 0x2da15dc17713e2 0x5dc15d82fb0eee 0x170c44e40b790fa 0x1734601417790ae) (w 0x12461ac89cc8577 0x1dde280853b0aed 0x1c488c5cd10a5 0xd0c5e949cd816e)))) (q (q (q (w 0x96454649f186d2 0x3daa503c5830a12 0x347c2a689e113ee 0x352c3108c5106a2) (w 0x122a52fc6df0e76 0x21dc294899b1e6e 0x253406c80e101be 0x16341b484471102)) (q (w 0x160c52f86a50be6 0x2dc00385b9139a 0x145468d4a6190c2 0x2984593c7490be6) (w 0x170443c4a61939a 0x2dc0038a6117a7 0x4cc1cf899a94c3 0x2f6622381af129a))) (q (q (w 0x301c633868f13e1 0x29844e6844703b2 0x27c62e3887a939b 0x2dc4e68a61800e) (w 0x8d41948dd8816f 0x3dac11e891a939b 0x301e16082da9807 0x2752608cea906c9)) (q (w 0x43c24549d588aa 0x319e3a389089827 0x15f46bd8cc30781 0x35cc25e47778eee) (w 0x31be4e485f31322 0x264463789091b2d 0x174c35987450be6 0x21cc633887698df)))))) (q (q (q (q (q (w 0x174c35980b71f1a 0x17cc5038cf89913 0x322443e4c8b8ba2 0x3e444244c8990a6) (w 0x174c6338c6f108a 0x212c41d88410d66 0x2dc49684811912 0x3c422a893c9913)) (q (w 0x334627289f29987 0x11da66fc6250cd5 0x33861bb89ff0056 0x23ba608cb751821) (w 0x201e35386df100e 0x105c1d1899d1845 0x360c2b2499d80ba 0x34ee5ab885299f3))) (q (q (w 0x353e7b182bf05b5 0x34ee41f81af1a75 0xd926acc29116ed 0x3aa450ac363142a) (w 0x35ae0e68ef49acf 0x35ce03f81030319 0x5840ca8dcd0159 0x360e0338852832b)) (q (w 0x1ffc4a081cd0ec9 0x296443d82671a9e 0x1a9c2cc85cd1916 0x214c4308f3b0a1a) (w 0x37041e48bec9b0f 0x3aa40fa836116e2 0x1d6c3b2880f0f36 0x220410981cd1842)))) (q (q (q (w 0x1cf42e482a31a9e 0x4bc0868d871e66 0x21dc7658f3b1b06 0x34ec429886110e6) (w 0x322605b85991912 0x2ca69dc09b0349 0x26c0d28d4f8802 0x3226644883e9b07)) (q (w 0x34ca13dc27b047d 0x3794584862d14da 0x220436f86b30dda 0x357428b8f649613) (w 0x220436f8f171612 0x361e28d8cf69613 0x2c242948a2510f6 0x29f2584c0b710e6))) (q (q (w 0x1d144408a7d8a52 0x21f443b8b090e72 0x24b605b892d1912 0x21cc35985db18cd) (w 0x322405b892d10fa 0x2c2614f8ea8925b 0x36262c181db13fd 0x337a6c6c68f1a65)) (q (w 0x1d244e282b70876 0x1fc0dc819499bf 0xd8c5848366832b 0x113436c84d29613) (w 0x145e28b8d5c9b27 0x19cc1608c571819 0x303616f82db06b2 0x3ab400780f11185))))) (q (q (q (q (w 0x220460681c91d8e 0x160c5098d891806 0x337c43d805d00ae 0x6a40d580531052) (w 0x1754353812d025e 0x300e05b88730a1a 0x1adc39e854719a9 0x345c4d44c0d8dbe)) (q (w 0x26a62d785b318fa 0x372427e81591b25 0x107c3c387eb0fa6 0x179c5b8864d1282) (w 0xcbc194835d0e1e 0x1e1e05b86ed064e 0x8b4461806d11cd 0x1e1c16f81c91d8e))) (q (q (w 0x1a9c24089a90d0e 0x21ec44080b710e6 0x7ec47380889353 0x26a605b88731352) (w 0x359c58482331281 0x1745b8c7651613 0x20a40df89a90266 0x156446385c707fa)) (q (w 0x284c087810d0216 0x30344408d890b06 0x21cc60186a70a1a 0x2c9c43d85d5016e) (w 0x37444ce49a990c2 0x6bc09985290aca 0xea41e583b89807 0x131c24385271842)))) (q (q (q (w 0x2bf421289e300ba 0x303643d81af0b8e 0x2efc62885171b19 0x303439d8a5f1a96) (w 0x300c44086df0d6e 0x21dc0d7812d0266 0x1a9c35e83051352 0x24b42ea80b710e6)) (q (w 0x3a1c681492d9912 0xd7467942838506 0xafc16c49a9864e 0x24b6496883e94bf) (w 0x319a171c0f105c5 0x90c1b34c038d66 0x3232606c32f05be 0x10947864c898966))) (q (q (w 0x32263a38c8899ab 0x2ea66fc05f0ebd 0x3c5c05dc6a70a36 0x359e1ff83c099e7) (w 0x11f452083710b66 0x1a1c34886e30dc2 0x36362ea85830d4e 0x8ba6c9c5c70c89)) (q (w 0x110c6908305008a 0x364c3268609051e 0x290443e887b0b8e 0x1c2c38385e7067a) (w 0x1a9c2bc84151b1a 0x1754286858304ee 0x16bc20483c0867b 0x11f452083710b66))))))) (q (q (q (q (q (q (w 0x1a1c34886e30dc2 0x34862ea85830d4e 0x238a19ec1b90679 0x9dc19e8d2118da) (w 0x34c2ea850d0b06 0x14346904277925a 0x21dc5938276867b 0x238e740885284ef)) (q (w 0xda40dc8579082a 0x1434353869108fa 0x1e9c13389ca964f 0xb4c0e5867b0db6) (w 0x1d7c3cd87dd1dea 0x19c1c1875b0eca 0x166422288531486 0x363615d80d501b6))) (q (q (w 0x363423e836911c5 0x34c15d8b270e16 0x6e42bc84150d4e 0x238e43e850d0a42) (w 0x238a593c2a10429 0x1434353892d1916 0x19ec36d8c1091c7 0x122c16981cb024e)) (q (w 0x1e6c3ee84451dea 0xda43ad876508fa 0x19c5708e810706 0x35406d80d30b32) (w 0x6e44298579082a 0x304615d850d0d4e 0xf026c6c3710781 0x11f43488d9798da)))) (q (q (q (w 0x1a9c2a2853b1b1a 0x21f40698c110a1a 0x1a9c2868c8a9823 0x238e49688e31822) (w 0x36c095805516e1 0x238c43b405581aa 0x9de05b887304ee 0x120428d84c115ed)) (q (w 0x24b40698a7d0ab2 0x9de05b887304ee 0x10542b785a70761 0x43c0938b7091c7) (w 0x1d9253ec0d501b6 0x2bde584813100ae 0x245440e83f316c1 0xdec2094b61891e))) (q (q (w 0x68c1e0848d0512 0xb5c0ae845b0cf2 0x2c40e4800f010e 0x35dc1558ec700da) (w 0x1e1c47188290132 0x354069812b0356 0x14840dc86a70a2a 0xcf44618af70a5e)) (q (w 0x160c2ea8d891426 0x35406d80d30b8e 0x6e443d8a7d0a2a 0xdec3048e8e867b) (w 0x22419e848f122a 0xc1443d8a7d0372 0x1c4c3a9851501a6 0x4c2182c92d04ee))))) (q (q (q (q (w 0xc1443e433d80ae 0x37241e68646860b 0x1d9440e877b0e2e 0xd341a58ea90f4e) (w 0x85416a81cb06c2 0xaec53e82a300aa 0x35406d887b10a6 0x21cc182887d125a)) (q (w 0x18ec7994055816e 0x1c3a02ac27700aa 0x2b942d789cb0c9e 0x222182c6910d2a) (w 0x1a2c1828829036e 0x1564260893d17a2 0xc1628d86a70bb2 0x1d4c29480d30902))) (q (q (w 0x2dc43987130ab2 0x255c1a68dde8f0f 0x308c22688e39a62 0x238c5a44af7882e) (w 0x105c1b484450e2a 0x130423b84790b9a 0x35406d80d30902 0x21f46c085650ab2)) (q (w 0x146c0d785291ba2 0x18ec37686a710a6 0x1e1c38985590ea6 0x238e2948af68f0f) (w 0x9dc02a878710e5 0x169a02ac92d016e 0x19c2e58b070982 0x169e1e283ac84ef)))) (q (q (q (w 0xcf23c3c10f1f15 0x154430433d821e 0x1b8422989c080ab 0x300c43b49c18a36) (w 0x3e2443d4af78bb6 0x2bde57b8529122a 0x24b457b8a7d10f5 0x1d1467b4a7d80aa)) (q (w 0x21cc02a851b14fa 0x322443b4a7d816e 0x24525b8c05515ef 0x394a48ac529187e) (w 0x238c2b24bd1824e 0x2452601c5291cf6 0x154496887b17a2 0x1a742408c6f16e2))) (q (q (w 0x2dc4398a7d00aa 0x31bc3a28d86922b 0x3224513886694fb 0x29f25b8c0b710c6) (w 0x1a745b8886b0902 0x2dc48a886300aa 0x2204141887680ab 0x299a48ac6a700aa)) (q (w 0x221425f873d0a2a 0x2dc2408915111e 0x1b7c679491580aa 0x116e22d83c094fb) (w 0x27cc4088d231e89 0x4ac3ad87690916 0x2c1c6f687150252 0x24f423b844506d2)))))) (q (q (q (q (q (w 0x12042e384250982 0x156406a80db01a6 0xa3238ac87b0a36 0x7e4155809906a6) (w 0x24f60db8e050c5e 0x24542cc871510f9 0x2dc439892d00aa 0x245602a88808e2b)) (q (w 0x1c5448a873b14f9 0x378a38ac0b710e6 0x29f25b8c62d0aaa 0x245638a89150e72) (w 0x2454447873919d5 0x1c5638a8055016e 0x31445df85171a65 0x1adc36f873b1a96))) (q (q (w 0x214449e88268a2f 0x1b7c2e382770856 0x145c435828310ce 0x34c240886d0a36) (w 0x2dc4978863125a 0x9de38a805510e2 0x201c57f854d13bd 0x29b443886ed11da)) (q (w 0x1af435b8b711e2e 0x218c13b88710e72 0x15605b80550e2a 0x87e2db821f0b59) (w 0xf541ec8cc108f9 0x15602a883e84ef 0xa0e296844d0915 0x39213bc6a704ed)))) (q (q (q (w 0x381228bc7570ee2 0x19e416b4715836e 0x209e01d8a108ee3 0x21461c18059091e) (w 0x145c7ae844f0915 0x21ae2e58f2e90c7 0x21ac294885110c5 0x2e428b486d8546)) (q (w 0x245628d893c91db 0xd82496c7a51b19 0x152497cf3b1f02 0x104402849df81f2) (w 0x2b2508c3910b6e 0x1b443f040ad8126 0x36323f0c71d12b6 0x3c0fd806f1422))) (q (q (w 0x1a543458bdb06ee 0x12d4634845308aa 0x256e18189df00aa 0x12d44ad80f919e1) (w 0x87c181495b80aa 0x941e081570806 0xdec2ba83d5001e 0x6f4245848d0a42)) (q (w 0x1a2c5ed810b0a1a 0x114c22a8695088a 0x15425a80f918d2 0x21dc4ad80550232) (w 0x256e21a83c0843f 0x14342be8d7b0a0a 0x14160de8749096a 0x87a4efc3fb16dd))))) (q (q (q (q (w 0x1a94284421f95ee 0x2e7c31884429423 0x1c546bb8277087a 0x20a42ea808900ee) (w 0x1bf407c851b10a6 0x1d4c43d85290ab2 0x17745e042778ab2 0x281e2e88a068dfb)) (q (w 0x19d42444a6d8be6 0x20c6213883095ef 0x360c0ce84dd0349 0x109c75c44dd8132) (w 0x2dc6229869a96df 0x34ca5cfc6791175 0x28c25e0c6df06a6 0x2f462f98c2508e2))) (q (q (w 0x31543bc86e11b19 0x31525c5cb8b0ef3 0x188c2388d8d0dc2 0x27242f98c1d182e) (w 0x18c7b049c98d4e 0x11f40698f1e9823 0x399423e4c1d8d4e 0x14e46284c3f8b2a)) (q (w 0x32262aa879298df 0x2e2a645c50d19b9 0xe442db4b8b8a1a 0x328a660c63103fa) (w 0x309449589910d1e 0x30962ee85f318aa 0x198a651c6911a01 0x1a1c6334663885e)))) (q (q (q (w 0x143435388ea98cf 0x161465148eb8966 0x14343538c2d0e16 0x1434353870b18ce) (w 0x34c09745858966 0x328e2a18f1a98cf 0x32266328c891ee1 0x218a593c065164d)) (q (w 0x8243b84cdd9e5e 0x2ca104caa51176 0xd9c0dd809b051e 0x19c42782090abe) (w 0xeb441c841500a6 0x22b41c08f5b0752 0x105414786688ee3 0x692675c56506ce))) (q (q (w 0x1004219882311f6 0xabc4144401880a 0x6c4200866915c6 0x182467581a9035e) (w 0x14a438e87190692 0x36345fa88530ee2 0x29b460e836906ee 0x17cc67d86a7059a)) (q (w 0x315437086d10d22 0x2a14430892b064e 0xabc11f44018a36 0x6ec0598255080b) (w 0x194422882f0136 0xeb420a805300ce 0xda46c683810752 0x29b444e8177183a)))))))) (q (q (q (q (q (q (w 0x100442b86a7059a 0x315437086e30d22 0x5dc542886682ef 0x5de6bc851b0802) (w 0x2164212838115c1 0x217c41d80f914fa 0x35a2200c6a710b6 0x9d432346e38bce)) (q (w 0x22ea3b8cb151262 0x20ca42bca3f0ce2 0x5dc43d4867884e 0xc9c4f28852947f) (w 0x14843714a6d947e 0x217c20088ef1782 0x1006353851b084a 0x14a413b885710b1))) (q (q (w 0x20ec15d84010e26 0x357439944018d7a 0x179c2ff86470c12 0x337475746e391de) (w 0x2dc571826710a2 0x23be2e4851b0546 0x21c4371c51b0dc5 0x17241b0834911de)) (q (w 0xddc00748718546 0x1a4408c8c3f11df 0x1c1c04c8a970d1e 0x146c1a28ae304be) (w 0x18242f387331072 0x14842af8cd30c9a 0x6bc0d486a710e2 0x17241b083490362)))) (q (q (q (w 0x213a438c3270546 0xd240d788710dc6 0xc9c15185c906c2 0x21b449746e3950a) (w 0x2dc29482a310a2 0x6a40d784010dc6 0xc9c51f817714da 0x2de20bbca8510c2)) (q (w 0x179c66a440184ea 0x214c28d85c90e1a 0x11f20bbc177147e 0x5dc43b46e381fe) (w 0x21460388be682ef 0x1ac1e084330165 0xb8c0b0800f010e 0x3e40c38905031a))) (q (q (w 0x21b66ed84fa830f 0x3082438c06b029d 0x16c515492f80b6 0x28fe1578c8280b7) (w 0x286a536c52919f1 0x238c45d8f2f0532 0x6bc2b28a6d16ae 0x238e294848b021a)) (q (w 0x29f638c82750c35 0x179261fc671119a 0x7242ca85910b06 0x193410a83690bce) (w 0x320e152806515ae 0x30fe3e98817187d 0x17c1c0848516c1 0x1c6413a83b115c2))))) (q (q (q (q (w 0x11f41b488cd0ce2 0x309c1d64485888a 0x2d8645d8381088a 0xe0433a8abd091d) (w 0x7f40074c279176 0x27c0ae8a890dd6 0x1c543958239047a 0x229c08585830d6e)) (q (w 0x122445d848b06f6 0x105c6ee8833089a 0x15946e88415084e 0x2dc24086ed0ac6) (w 0x27e39d80f90a36 0x26437588f90349 0x109c419871506a6 0x1bae0da825f082a))) (q (q (w 0xe0438a8db5114d 0xf2c03283a91066 0x1bac2b3886d1cf6 0x27c29085270a46) (w 0x1cec42d851b01f2 0x5dc05b86ed0dbe 0x174451f409f8ab2 0x20e445680f90e2a)) (q (w 0x3b341b348f98be6 0x214c47c8a1b0532 0x132c24488bb0746 0x109c20b8ddd089a) (w 0x1af43a980b70dda 0x13946e8855902ee 0x27c2b284150ac6 0x2e245f380b2947f)))) (q (q (q (w 0x20e438a82af0132 0x2e260da8415084e 0x20e41c0843311f1 0xf2c1e080650752) (w 0x159c43683c31cf6 0x146c07c825f1712 0x148c4ba81b51382 0x28fc29085290a4e)) (q (w 0x1204376809f0ea6 0x15640bb86bd016e 0x28fe04d8a96813f 0x21625c4c9e3013d) (w 0xe0407c87151b6a 0xf2c78683a9104a 0x21b427286df079e 0x2dc37684250ace))) (q (q (w 0x2e2429085270a46 0x18ec3a986df0856 0x5dc35e86a7013e 0x105c436409f8ab2) (w 0x37442b280b70dda 0x374447188809713 0x2c9434888c091c7 0x238c41f4cd58686)) (q (w 0x158c5c4844d0996 0x5dc429887b0e76 0x238e4f1809f0ab2 0x2140698db51185) (w 0xe04055812d10b2 0x19341d4828f090e 0x39ec1e783cb00a6 0x1094007886d0126)))))) (q (q (q (q (q (w 0x13046618eb315fa 0x216c2158825036e 0x25d436f873b0a36 0x2dc24086ed1076) (w 0x15640bb86bd0d4e 0x148c2938521013e 0x2e3423b48c391c6 0x2d5c09880d3090e)) (q (w 0x1af424084c100ce 0x14a44278b898ab2 0x21225c6c73b0a36 0x2e265c6851b1712) (w 0x106c11987c1069d 0x249c21083090ee2 0x1d4c1b283270dbe 0x2e2431d82a313ca))) (q (q (w 0x14a429385231186 0x1a9c376809f11c6 0x27e2ac81770d7a 0x5c22780590ead) (w 0x37b43f28489075e 0x108643684fb06fa 0x1cec35384851101 0xa04221448581f2)) (q (w 0x195432e871509ba 0x23e441c88ad0cc2 0xc0a330c0f90e76 0x1dc62f988c10686) (w 0x7243f2c2f510c1 0xd6443182511e76 0x1bfc38e8a1b06b6 0x19843b886930da2)))) (q (q (q (w 0x1214245810b029e 0xe04029805f01f2 0x1dec1d483b106f6 0xecc1e783d10796) (w 0x120437685610842 0x6a435e86a7016e 0x214c04f81af0362 0x27b202fc55902ee)) (q (w 0x1424418871504ce 0x2dd410982150392 0xe041d188f91696 0x107420a85f30d4e) (w 0x337c1d6425181f2 0x113c23e83690ef6 0x3e41288489088a 0x105c20e87d30fae))) (q (q (w 0x27c0d886a700be 0x15640bb873b10a6 0x94621983c080bf 0xf4647c88390872) (w 0x83c0e4850910f1 0x186c40c87a103ea 0x1c7438c834d06b6 0x22ec1db85f30d4e)) (q (w 0x1134244848b007a 0x113445d83d10db2 0x27c0d8805f098a 0x15640bb873b10a6) (w 0x9e424a405f8a36 0x1adc54480530f4a 0xf2c45383b10b06 0x2b84210837b1586))))) (q (w 0x3e42ac84810ac2 0x7d604c823d0472 0x36341e085ff0f6d 0x105437585550a9a) (w 0x242c0f90a36 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(15,1315084628981489668),(16,7969822190145161576581),(27,3837386691973973835783),(32,999917878961578119),(35,10773137257317103992836),(37,74357498236005667501695111),(42,1139537711398584407),(45,238713322386694149),(47,344405802637931985292489234767514029506647),(48,22541666254865),(62,9187550532977523703905),(68,76473081477272187075559572),(69,127006747828393),(70,92915712581717),(71,108313439240333),(78,62871780364736985262334088),(79,626462041376947899604946051104),(81,1148538315932745878),(82,1153058409375523029),(86,7674566190327542120583),(91,16979255381),(93,1153060609606721710),(95,69827377356839),(99,75264709141079201391853694),(101,1121528810715463782),(102,12081062043),(103,117661972979867),(113,490925348289396781),(118,117108257235078),(136,1819524076835577909),(145,7674638263316085088398),(157,619044377583625476291826188443),(163,4169459613796068098093),(179,9224371956933029675195),(181,130300517498933),(185,52896740328292604724740232),(186,549712177088217122676359151752),(187,77380587516760990008942679),(188,7674638250120938897544),(190,72845455256526777146785932),(195,4888605472479574802464467135373454),(200,1004423675800354956),(202,8301732974134400450693),(211,563000534983155732),(244,468425493705179204),(249,906210496653181138926179958844),(250,7040623872447554901358022793687037179459007270733393698189515396381016105),(257,131404995559591),(258,126455716831366),(260,257522661479593905894149398537),(261,4169432591649823129647),(262,6510329873),(267,9003002017000365129861),(270,508933148923707417),(271,9335092949921024442455),(274,9335043386134056067217),(283,77380144799411771899764896),(293,75264155684703894810968198),(296,1085487370991141009),(303,999920074293977235),(305,8744603462786767601812),(315,2832539047179649348330008970036219232180166696),(317,105015844151468),(318,6494042131851214160008),(321,69825095983126),(323,1040455223477985427),(334,32988368936977),(348,1080961229026295973),(349,131952670613609),(353,9335137992517053178016),(359,1099010815397568681),(369,990909028627644563),(370,102266997989525),(374,846777897163456660),(379,101167217877125),(386,23478191431495397912184589402091213074861919027225),(391,1819488887564034066),(395,1135011022027194523),(399,563017031214342189),(400,1121523864994226360),(401,9076897086833086128283),(402,1126004373065261234),(411,4575067281746565644332),(414,47830903496711),(419,138551150149807),(426,9371945884229978734734),(431,88255421988844984502124548),(458,1148557009241252031),(476,224306412503116),(478,508963939007643716),(488,42208120912554400736684996903553515536),(506,38387453479846891496267846),(508,77380661420849020725223623),(509,224854020571180),(510,69826572378191),(512,567514580172357676),(514,1085469776657350801),(525,1837530776884428881),(528,168797335924357174176625349225253557600297),(529,563003284902903825),(533,76473782561602588541460497),(544,131956429430928),(545,1071984270166769830),(557,9224371956932157210771),(558,468400752277372935),(571,990910679573102740),(575,9261364524272049627284),(578,5172640919134462539509263883837521),(584,553977392339886100),(586,594278926303732227210487120008),(587,9445746397715198877729),(588,77380661375799826956157078),(590,999917878962077846),(593,1148557009912430812),(605,76171182140351089174904980),(614,52232909922324),(615,1148554809278136489),(622,42207532655818064223487422742362464392),(623,14905230449475850674213),(624,116562259910788),(642,1139543211977121945),(644,1099010816069132452),(651,3099161102320341663748),(665,132504305901737),(666,4649007398023202455628),(683,628941247698974383220416757902),(704,26106183779),(706,9445872513349314060476),(707,7969822190145161560196),(708,73753072152125359902728340),(712,129757942939812),(715,131401304367238),(717,34156250045217882449068076),(723,468418896635412488),(724,68010194893611054185111712),(725,65288783476248604302254213),(728,140204444623032),(730,99517144965267),(733,4686017992406793510960),(747,1148554810352263394),(770,468400752277372953),(793,508960088904769543),(794,131957436235919),(804,34156139369251540314693640),(808,4685909891720541315093),(811,1008875041712414745),(812,382835108740366361),(813,9113736524086650511524),(817,9445818456959310561487),(863,37782363340203724858834988),(870,1153058409375531192),(871,192970331111500),(878,468425493705162760),(881,73752592523266994365440153),(894,1148554810553671896),(902,1153060608667254972),(904,382838957635182617),(906,1139531663681945745),(913,544997684566949905),(914,77682892848727232232439986),(917,5213210694031190194550834958860433),(919,9445881522749001294014),(921,1153061708313116862),(922,968391031027835033),(939,213856219611140),(940,2576173062949496708950326680076364),(941,216055242866692),(942,108099036648620036),(943,218254266122244),(944,73751411801025942761144454),(945,213858904293420),(946,222652312633348),(947,3318039),(948,224851335888900),(949,7748447747163028619411),(950,69827176136751),(951,3350793),(953,10625756965009499553808),(954,3350805),(955,77380587521268441148989600),(956,77380587593326034985533609),(958,1153060608666992819),(959,3350807),(960,990910679572709509),(961,3219739),(963,391835709717291015),(964,17593863929873),(965,3350817),(967,3219749),(968,3252517),(969,1153061708514443439),(971,3350821),(972,9408965512751395758175),(974,3252519),(976,3350823),(977,216057927548972),(978,1148555360443424943),(979,217707194990636),(980,1769946542883889170),(981,222105241501740),(982,990910129817165977),(985,213861052039244),(986,216060075294796),(988,8191322747111268819079),(989,1639371844329504829),(990,1112492474403037332),(991,83568588398613),(992,3350847),(993,9445872477612233072813),(995,3252549),(996,3318085),(998,3252551),(999,3318087),(1000,179771359150084),(1001,222657145061452),(1002,98966247743509),(1003,217709342736460),(1004,27381252195),(1005,26374619235),(1006,27112816739),(1007,33853465129440271045066768),(1008,5132053815797784379497192742101012),(1009,3318097),(1010,9002857882567748780084),(1011,3219805),(1013,3318109),(1016,192965498683396),(1017,3318111),(1018,7859263343236157448361),(1020,3219821),(1021,54429382639636),(1022,18135842856281024290144260),(1023,18135842856281025699545094),(1024,9445818464106941522125),(1027,9445881522747256512685),(1029,3285357),(1034,1076422440328634416),(1037,1787976885586771972),(1038,1787980734951243780),(1039,270245118056177705),(1040,9408924968811891458255),(1043,508929299424804871),(1064,84122438606985),(1067,572019281996005463),(1070,38085258954455229361668140),(1074,828761849185075333),(1075,1080943082923106385),(1077,508933148923568133),(1078,4575211414528975290444),(1080,55616491349509745386070151),(1099,1121515609998917656),(1108,572025878663045173),(1114,887277852578979900),(1117,56631157776466),(1118,463924093772251215),(1119,131956831363177),(1120,1139548160517644476),(1122,69827377741886),(1123,1677885457),(1124,779213455983067284),(1125,563009333223923780),(1126,69825297276990),(1127,9408812373322977894598),(1128,56631157776406),(1129,923346238124015764),(1130,1071984270166614182),(1131,572024230469492798),(1132,117112149426308),(1133,1153061708313116883),(1134,9187514495383337353363),(1135,17593863946257),(1136,123710025089228),(1138,51682885394454),(1139,117107988676740),(1140,62126433706001),(1141,9445872513349314060436),(1142,3099161103420054618116),(1143,117111210000518),(1144,999919526551486614),(1145,9408852906269715611798),(1146,140202162692249),(1147,9002984003701568995476),(1149,10268893316),(1150,134702322122872),(1151,9445872512251077689564),(1152,8302007711854148894856),(1153,8302025742199402438809),(1154,8117414157133347430533),(1155,9335174030110970544343),(1156,9445854497302006997205),(1157,17114325164),(1158,1148557009912398040),(1159,4464621033075656753200),(1160,11275280489),(1161,1108009217821393049),(1162,77078356093382530174189713),(1163,65287897906426778783719557),(1164,9408915958863186460847),(1165,1148557009576796334),(1166,2875675),(1167,68727664902197),(1168,855768051907453070),(1169,810731501985128533),(1170,999883789940473998),(1172,238718270792957957),(1173,1153060609002799292),(1174,77078245480474834059698351),(1175,15089828488003660734473),(1176,3320765255823988736044),(1177,9445854496202025525432),(1178,139100570427539),(1179,117110136283270),(1180,140204444541135),(1181,972861642219094152),(1182,77078356093386378464886929),(1183,14832804046),(1184,222105442885678),(1185,101715093651496),(1186,1841985443277717510),(1187,105015844151461),(1188,554003234286264407),(1189,9445872508950931939516),(1190,47834460618772),(1191,9371945885879246176398),(1192,9297843613625530097688),(1193,9445854497302006636713),(1194,1013428677844189334),(1195,69825498669118),(1196,9335052421375286984858),(1197,1085491219885859022),(1198,16980353230),(1199,382843355748802580),(1200,9408961008054606430392),(1201,572019281996005438),(1202,70126220762169645747732615),(1203,140204712566880),(1204,79172420993056),(1205,1153045214564942032),(1206,436895898602676292),(1207,105010944090144),(1208,74357940935341591244529842),(1209,121504424476732),(1210,9371909852130196578344),(1211,9187586561773535666329),(1212,1139538264241840292),(1213,69827377725500),(1214,1099005867595538637),(1215,73753330478607133639844046),(1216,136901614051380),(1217,136901613223960),(1218,1121531561642492073),(1219,84122639843460),(1220,10268876934),(1221,69827377725493),(1222,5111771407403501696471286104228000),(1223,81919790981188),(1224,9335174030110164943016),(1225,45633759518740),(1226,69823731201487537983512728),(1227,201766424133708),(1228,33854018585810625662386222),(1229,572010484829143110),(1230,314466089897991988142162518025),(1231,108308875313222),(1232,136904298930200),(1233,9445881522749001547998),(1234,83572547723273),(1235,27203708975700767997501446),(1236,5132068673496107380244853863981089),(1237,3320792278522472734724),(1238,76171329727821077353693380),(1239,623994324093810174514053849224),(1240,628949711360505988119847665819),(1241,139100905971886),(1242,1067415241073754160),(1243,130304812490874),(1244,572010485164728352),(1245,178676679950412),(1246,77379554490089513927573649),(1247,1148553160883421371),(1248,139103120875733),(1249,16980336855),(1250,9445872510601608790190),(1251,14967038156),(1252,77380587629366378084606049),(1253,16980091054),(1254,2176954518968452923398),(1255,130300517498972),(1256,109413085282471),(1257,9335178535359059820717),(1258,959364587232329875),(1259,69827377856604),(1260,62128917299292),(1261,76473634987712128990462130),(1262,62870046267194771252543621),(1263,33854018585804027250196524),(1264,132503634845865),(1265,62128917299232),(1266,62126433837088),(1267,11878760480),(1268,9445881521099734106327),(1269,53332622934041),(1271,1153058410315186392),(1272,16107118697),(1273,62128917282848),(1274,9445818464106941382829),(1275,633898146676441616215547707565),(1276,1153058410315186360),(1277,495453140528291910),(1278,4058752127208035762198),(1279,1044959372659425413),(1280,53330475188249),(1281,563003283896442905),(1282,140204578291884),(1283,73753367390112425998450856),(1284,66498890031610683836121220),(1285,101716705206406),(1286,617055278336622609),(1287,68723033899040),(1288,1139543212715466916),(1289,1139538264241578153),(1290,1819516376025833504),(1291,508960088904769561),(1292,130300517253180),(1293,38387896282777701094899756),(1294,1139532216055480524),(1295,68727664943149),(1296,563017029805252677),(1297,7674638264415596716168),(1298,62128917299225),(1299,572019281593294873),(1300,131947905663008),(1301,238708374114467845),(1302,83015275585544),(1303,114905944981512),(1304,1121526065158439108),(1305,1121526065158438981),(1306,50583239548948),(1307,1148539963320828054),(1308,53327991832584),(1309,73753035303646265017598037),(1310,4132561614353581309996),(1311,8191286718313780134033),(1312,1040433780048076967),(1313,468418346409599001),(1314,990912327162527892),(1315,9003056067342853505173),(1316,4685981958661636636759),(1317,1139547610023633080),(1318,6510313489),(1319,563000536660877337),(1320,75566940623001156505264275),(1321,563003285439946777),(1322,468412848717242393),(1323,12685058222),(1324,140754468741294),(1325,68725651431484),(1326,563000536661000252),(1327,32989308690452),(1328,131949516218453),(1329,563003286044188704),(1330,140202498285778),(1331,1153061707440685272),(1332,116561924366501),(1333,382835107532316680),(1334,572010484829118496),(1335,62126567981073),(1336,8560172024453847810101),(1337,9002839869819446468756),(1338,9187577559523090243768),(1339,1148557009711145185),(1340,9445881522749001547966),(1341,136904701427878),(1342,906210496653181138927253831743),(1343,572010484829044758),(1344,8117414164280642797713),(1345,32988100558865),(1346,140754468642997),(1347,7674638252319962153096),(1348,77077544414117043620905126),(1349,74357239914028594649227462),(1350,73753182904654541010337960),(1351,139102651064473),(1352,972878684850667668),(1353,563003285440167968),(1354,9076811516241478590614),(1355,999903581149773966),(1356,9076811514592278274246),(1357,1153058410180960440),(1358,1148557008301613246),(1359,1144046262788087982),(1360,8117414164280978440340),(1361,38387490413869084560539692),(1362,468430992404308006),(1363,604180027954741832651149353093),(1364,4685981958661636407358),(1365,69827377872990),(1366,9445746394417134698656),(1367,77380144799408473029337248),(1368,9076870067985173766183),(1369,972894630654935133),(1370,136904701575352),(1371,1139511872942538905),(1372,508963937061052424),(1373,990895284665188500),(1374,88859885128367218314510359),(1375,1153060609606951100),(1376,8855473099851636269140),(1377,1080981565830127687),(1378,9076843046387410083975),(1379,7305698876042572267655),(1380,1153060608667197628),(1381,572025879736934494),(1382,5030646720749273548753976197185702),(1383,1022420481855627428),(1384,1022418282630906004),(1385,9408852906269715513494),(1386,1085494518219325606),(1387,468418346275381265),(1388,56630687973398),(1389,1153058409979510968),(1390,495453140528324646),(1391,9408839372927153651857),(1392,4949452701289053749914950640992326),(1393,140754468700334),(1394,74357830281905344559308966),(1395,72846082459336082153635976),(1396,6494006103054195196039),(1397,1139547611097366712),(1398,1139534415213011092),(1399,1108016365787996358),(1400,73752444949314401467441285),(1401,69827377872958),(1402,77380661402831873436532908),(1403,54432134520902),(1404,9445881516150925017260),(1405,1130537662727880868),(1406,62128917282841),(1407,9445881518899099713708),(1408,6493974569610130817105),(1409,7047444454062500708488),(1410,3136320334185749331972),(1411,508963939007627272),(1412,1819524076029780000),(1413,140199880671404),(1414,4685972947612547407904),(1415,14429888659),(1416,3837314625581896466439),(1417,387322213545590788),(1418,4575283472122610548780),(1419,572010485097603104),(1420,1148557009375387838),(1421,1153061709319692478),(1422,633902378470248625024578281678),(1423,1148540514956067020),(1424,3099287204209620992004),(1425,9003002018649834406069),(1426,1139529467276443829),(1427,57177356402705),(1428,95119098388615),(1429,508960089911697440),(1430,22542136057878),(1431,68725651243067),(1432,9408965508355497582782),(1433,14429642884),(1434,69827176046639),(1435,69825296998447),(1436,9408979023553701462238),(1437,1139542110049312935),(1438,68725651120160),(1439,8389361723),(1440,468430992672219143),(1441,382828510462550021),(1442,468430992672809039),(1443,77380661380308928101482672),(1444,2515249074903823188992562502352900),(1445,8523595835),(1446,9003002018100078477460),(1447,572024229395554336),(1448,69827377455136),(1449,14967038078),(1450,468427692862652424),(1451,22542136057876),(1452,468427692124020744),(1453,631425591586668718407550746814),(1454,990910129817288885),(1455,972895727079120967),(1456,4949452702198146191360453035876360),(1457,69826370846779),(1458,9335137996365679403184),(1459,1148557009375387829),(1460,66800826171964430826479758),(1461,8892262985418631422092),(1462,68725181653069),(1463,468427692258435089),(1464,75566940623001157109457074),(1465,68725651497020),(1467,69822209974304),(1468,567488191557648428),(1469,9408947493957323702462),(1470,9076798001594171441302),(1471,38386863166017186210103340),(1472,68725584339012),(1473,9335151509363249086651),(1474,7231862348606625349765),(1475,105011884048467),(1477,9445872508951267549353),(1479,633902378211985201893505482950),(1480,9445881518900375175340),(1481,1824027674583752780),(1482,1783495277937418316),(1483,8264952076524132671509),(1484,1121517267924459668),(1485,123709488275664),(1486,77078245480477032680317118),(1487,56631157776435),(1488,9261364504478491115668),(1489,9076798001593969074199),(1490,138544975421525),(1491,68722698330144),(1492,74357498236005667501834374),(1493,73752444949314404689027219),(1494,633902378359595187678180262094),(1495,131956831232041),(1496,8523395679932774531204),(1497,52292129844532700460974216),(1498,633902378211998715990989471889),(1499,8117490733720645304465),(1500,9445881522748665798861),(1501,7674638264415596716172),(1502,8892267488468502978700),(1503,9445881521099734130863),(1504,9445881522748867182783),(1505,468427692862636064),(1506,574473698731854182975574147205),(1507,468430992672694351),(1508,1148538315999994054),(1509,9408961004756541432034),(1510,131407076188294),(1511,9445854496201354182809),(1512,626472924403049032666014458040),(1513,15436030057),(1514,9187451443338951557268),(1515,76473782561672966145056988),(1516,4685909891720541315092),(1517,9335065929974743072916),(1518,40878426359450087458638480498427609236),(1519,127556503502957),(1520,1085495067304034468),(1521,1148554809278136473),(1522,972894631594852500),(1523,689131017068421252),(1524,9335174030109896794296),(1525,1099002564899086405),(1526,13429720619805472890917),(1527,689131017068421254),(1528,972878684850626695),(1529,62129319985231),(1530,126455112474729),(1531,7969822190145161560199),(1532,7969961814928219381908),(1533,563000534983155748),(1534,7674638263316085088392),(1535,135805256892580),(1536,9003096603038974386349),(1537,21103766320481996301797768869240176644),(1538,508967237542346793),(1539,29139474219027),(1540,139102516609205),(1541,84122639941766),(1542,29140078297108),(1543,572013784035156053),(1544,468427692258304017),(1545,423386199231766535),(1546,6789122479188201316485),(1547,136905037242564),(1548,9076770979996407218326),(1549,12147925126),(1550,633901773564526878601759981621),(1551,123709890871500),(1552,1842020078028251140),(1553,28413077566733106960080900),(1554,77380587629368028023193768),(1555,10847153946333620658216),(1556,2515298598551167526545801852846121),(1557,9003024538847128756372),(1558,9445872506202488479932),(1559,508963937195335697),(1560,563003285842878496),(1561,563012082338471968),(1562,9224480056519031406770),(1563,84122774061188),(1564,9003002018649834406021),(1565,9187469459386929922181),(1566,53327991848980),(1567,314470623664994978326584606796),(1568,139103322218702),(1569,9445881505701805949078),(1570,990910679573217428),(1571,8302034753247350751377),(1572,77077913344508114605703313),(1573,68726725247029),(1574,77380661434359821083926753),(1575,846776247090618516),(1576,9445881521099398504670),(1577,4169450606598088532001),(1578,1153060609606951132),(1579,572024230469156911),(1580,9445881516150522241214),(1581,8191295734861366821014),(1582,544974042382540808),(1583,8523368657784919343254),(1584,9445881522748867354812),(1585,1153061708313141438),(1586,1153061708514320574),(1587,81915294171144),(1588,9335065929974743187604),(1589,9335178535359059959996),(1590,140754468946125),(1591,77380661420846272550281435),(1592,1044962118283944007),(1593,9076770979996205965462),(1594,1121518367436087446),(1595,990895282047778849),(1596,1040455223410622617),(1597,69826572509201),(1598,1076487318427402390),(1599,633902378359608698477062373582),(1600,9002984002601856114836),(1601,5030641768986533322563523849822225),(1602,9408960992110882447510),(1603,53330475032593),(1604,1153061708514320556),(1605,9445872508951267549365),(1606,140754200355032),(1607,8302007727800557535380),(1608,9076798002144061571207),(1609,8191327264457945718919),(1610,999917878962151559),(1611,1121518367436087431),(1612,9076838537839242788999),(1613,9187577559523157352663),(1614,1139543212446990500),(1615,8744680027829260558468),(1616,1153045214564942040),(1617,1148557008704381135),(1618,572019281996005467),(1619,74357129229057803783684231),(1620,1130525566757953671),(1621,6789163015433339699335),(1622,572025879736934462),(1623,9445881507354093682848),(1624,77380661308244735987212496),(1625,9003002018649833898131),(1626,8302007728900203028615),(1627,138554573168781),(1628,4132561606655657492524),(1629,1139534415481462938),(1630,9408852908469007302810),(1631,1153061706366836926),(1632,9076838540037728886919),(1633,139102718173331),(1634,9445746396615621009568),(1635,1013431976446263501),(1636,62129789796369),(1637,1135039063399170237),(1638,9224385468831423414426),(1639,9076798003793396162695),(1640,121503618965536),(1641,508967238012370985),(1642,1139540462594072757),(1643,77682819084261787967070377),(1644,1121517267924459673),(1645,8892253978219376681096),(1648,8560307184677793996933),(1649,122602056712224),(1650,10773344424549230477316),(1651,77380661380308926557970608),(1652,609136020754362200886062203014),(1654,1108005919353659542),(1655,9076798003793396162710),(1658,53330340872209),(1661,140204713058524),(1662,13503584177088541343783),(1663,1148557009912266936),(1664,9335065929974743187652),(1665,1148557009039925461),(1666,8302025743848535490655),(1667,9335178535360133562461),(1668,1837521980522930254),(1669,9445881522749001154671),(1670,3763397025106856566790),(1671,98967322140813),(1672,136901614182424),(1673,73753035303675407981904021),(1674,1148550408278778001),(1675,1144046262788145329),(1676,9335097437577800917128),(1677,77380587593334832286630057),(1678,47834460635158),(1679,9408911461862038323398),(1680,626473528496969908161036492948),(1681,1837528577726980174),(1682,88859885128367218314510342),(1683,4612235519711314026566),(1684,9335151509363248971948),(1685,1842018980395655174),(1686,563003285440069692),(1687,1099010816069132484),(1688,69826371084375),(1689,77380587633871626241040558),(1690,972861642084778119),(1691,563017029805056045),(1692,887277852243435580),(1693,8191286718314249896081),(1694,563000534513369133),(1695,972878684850651272),(1696,117661570228367),(1697,121504558719036),(1698,9002961468658854166676),(1699,954875284410507429),(1700,1139538264241643693),(1702,76171181631383852504711209),(1703,67405252188283597323616392),(1704,490949539357368390),(1705,631423777755100336306609701014),(1706,9408961008055076266168),(1707,572025879535558743),(1708,69822142816288),(1709,563003285574426644),(1710,17114587340),(1711,6678482547142590365841),(1712,572019281995980887),(1713,1157565307067269232),(1714,609138741206458775317888958598),(1715,119860794851527),(1717,727940178934488086356751859717),(1718,1148557009979580604),(1719,81917643235364),(1720,4169428084752130580505),(1721,8117526762517664243845),(1722,9261364524271848161428),(1723,7674633757517434462344),(1725,9445746396616225054880),(1726,62129789739049),(1727,12839492372788973043793),(1730,1148554810352263352),(1732,1044962121438535813),(1733,1139547611097366716),(1734,119861063303365),(1735,8302025743299115630740),(1736,9408979023553500029150),(1737,544997684701659216),(1738,121510263562405),(1739,1153060609606762702),(1741,56630687506451),(1742,5192910944804581875748044407046296),(1743,495453140528414807),(1744,1324083581899038729),(1745,423386199231766547),(1746,118207768879236),(1747,83023128215684),(1748,4649011904371877331020),(1750,563017029335531597),(1751,1918569481602930360324),(1752,11678351515),(1753,1315079681783144452),(1754,1148555359436914863),(1755,626467785914823264191076696196),(1756,563003286044188752),(1757,9335178535360133865660),(1758,9408852905719624155286),(1759,9445818456959444689056),(1760,508963937866604583),(1761,1139534415213011140),(1762,307043285955930541509908742220),(1763,68727664771117),(1764,38386900045993434027507756),(1766,123709689569425),(1767,1022438075987951764),(1768,53332622811168),(1769,9445818463007428714545),(1770,29319771904421380357472300),(1772,18135842874295424141901830),(1774,37480131907821365780660300),(1776,2140029502325107515398),(1779,508967238012510256),(1780,9408961000907847622825),(1781,136905774579814),(1782,468427693399597124),(1783,8560118009301034123397),(1784,1067474069577007252),(1785,71939646596761015184359593),(1786,67103352950413652806238343),(1787,3542193746401240399948),(1788,67103352950438941372235908),(1789,4686022496006420889679),(1790,761192459464155268),(1791,69824827506767),(1792,941314451910230057),(1793,8560329705974398263431),(1794,9335043388883304874129),(1795,1783478785128718412),(1796,1139543209023971481),(1797,8744770122914773704864),(1798,3320796782121629925382),(1799,572025878663061566),(1800,73753035303672658129092740),(1801,140203907670182),(1802,9076870068535266394247),(1803,459421593857802316),(1805,382835107062530056),(1806,37783101318059662709833774),(1807,495453140528324659),(1808,468430991934488644),(1809,9445881521099197178046),(1810,1071984270166507591),(1811,116561924366485),(1812,1787996129121157170),(1813,6789163015433339715717),(1814,95668787273879),(1815,9371945897974813687943),(1816,9445746397715535364256),(1817,9187491977934352736390),(1818,51683154124870),(1819,68723637919792),(1820,224854221955118),(1821,53330475089945),(1822,68723033800724),(1823,562979093835227141),(1824,161082346160172),(1825,68726725238869),(1826,98410317652004),(1827,999917878962077849),(1828,468400752277356569),(1829,828761848916770969),(1830,67623992074276),(1832,69827377856572),(1834,495453140528382039),(1836,382843355748802585),(1838,53330340872217),(1839,126457663250575),(1840,62126568210473),(1841,76774980760177028422090894),(1843,563003286044237904),(1844,222852783928994738480156295172),(1845,68723436593188),(1846,572024229798330447),(1847,572024229798355023),(1848,3099395315889243996164),(1849,8302025743299115614368),(1851,77380144799410672119685280),(1852,3173078699497383575556),(1853,468427692728123400),(1854,2271751207637107473953484406128649),(1855,8523726907),(1856,468418346275381273),(1857,3837206520499544596488),(1858,68726725271643),(1860,15053106176229332729888),(1861,68726724976693),(1862,27203708975711765798461486),(1864,62126568210477),(1865,68727060545581),(1866,508967238012370989),(1867,73751411801025943365296276),(1868,4169459613798215843917),(1869,29319956398883712532529156),(1870,436895898468458528),(1871,2555863417153823449613248563380300),(1872,37480869840641306955325488),(1873,4612235519711716900941),(1875,108308875436111),(1876,222109872152620),(1877,563017029469773901),(1880,572008833816616993),(1881,120960776315013),(1882,62128917037073),(1883,554003234286264358),(1885,468430992672546863),(1886,563017030140862524),(1887,74357719596934553157288071),(1888,74357129229057799958372487),(1889,121502545084448),(1890,1139540463667921060),(1892,14647097629632178044934),(1893,391835709247488007),(1895,508963938873499696),(1896,62126567923729),(1898,1842018978516606982),(1899,468412297619251205),(1902,9408979023552627589310),(1904,123616465476733266517180420),(1905,123709890969806),(1906,441403896880578610),(1907,572025878461669447),(1908,572025877991931983),(1909,123710025187532),(1910,15101305038),(1911,1567320846489067599),(1912,1148550411231920273),(1913,68725584339004),(1914,88859885123832280323784710),(1915,50583374045252),(1918,1677901841),(1920,9408961008055076266200),(1921,139104395993269),(1922,69277554966580),(1923,623995533130310265681993105540),(1925,102266461036689),(1926,508966138500743209),(1927,1153060607929073880),(1928,9261310487124506099878),(1929,1139547610023706840),(1930,508966138500743185),(1934,19663732835),(1936,1139543212379513001),(1938,722988416932649641539545645060),(1939,5922721114836959459402475278508036),(1940,609139345669368582630597296297),(1941,626473529050466816413817733289),(1942,68726724927508),(1943,468400752277233669),(1945,141304223629408),(1946,76473450434699698895233044),(1948,1783487578738401321),(1949,29140078370836),(1951,7305658333200229924999),(1952,4021858607171692167176),(1953,127554355568709),(1955,1116971880478941276),(1956,563000536124137532),(1957,9408915964910768808070),(1958,140203907670214),(1959,5172633493308612027649046307143830),(1960,10402971780),(1961,1315111018065862660),(1962,1639378441399410732),(1963,1783494178157273166),(1964,3136216737647807332357),(1967,468418346409451527),(1971,382835108136296470),(1972,102266125279367),(1973,77077581330138582339649705),(1974,27203708975707367282163756),(1977,8892267488468502978696),(1979,1139544861982810300),(1982,9408979022454055510207),(1983,4685981960860659482665),(1990,53329065615380),(1992,1121523308392357929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598879 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cac24a815d17dd 0x42c3d281fd04f2 0x122c2c186b71512 0xdec561844d114e) (w 0x2642428ae103ea 0x3e438a8239047a 0x1d4c41986df0a36 0x2dc24086ed00be)) (q (w 0x15640bb86bd0d4e 0x17e429809f0362 0x1f047aa8235069d 0x187c40888190ff2) (w 0xedc22682751176 0xf3c4d4842106c2 0x379c2b08f0d09ca 0xa8c05b86ed084a))) (q (q (w 0x1d4c0fac7130dbe 0x15640bb86bd0c76 0x1a9c04f885300be 0x22ec660884680bf) (w 0x111434a84530782 0x11dc23c83710d16 0x3acc00786a70e2a 0x8221a7ccc30a36)) (q (w 0x211c5b087e106b2 0x34c0828055107a 0x1a9c24084c1069e 0x6c441185590d7a) (w 0x17cc0d7884f0a36 0x7d442442098e76 0x17c41d82090ea6 0x15640bb86bd0d4e)))) (q (q (q (w 0x163202fc09f035e 0xda40598dcf0cba 0xabc1d783a900a6 0xf4438a83810132) (w 0x20e44e0851b01f2 0x1484353873b0be6 0x111410b41f58a52 0x42c08c8ad9001e)) (q (w 0xd4c6da81a510b2 0x209412f87150132 0x3e428d86df0d4e 0xd0c2f28a8c8413) (w 0x230434486b7068a 0x18242f383490e6e 0x334c78689a906c2 0x146c104887b0546))) (q (q (w 0x1d4c36f85210d4e 0x6c402f855f03ea 0x5dc35e809f0352 0x27c0d7883f0ab2) (w 0x37741d08e3480bf 0x29b42b185651ba2 0x27e42f80b70dda 0xabc5468343030d)) (q (w 0x209438a82390132 0x1cec0da809f0362 0x2fd42c1855902ee 0x1a9c2f9851b01f2) (w 0x17c2e6805f0b72 0x15204fc05f0576 0x12045fa84c119aa 0x17c2ac85f30d7a))))) (q (q (q (q (w 0x27e02f82bb013e 0xaec39d85cd12e9 0x5dc240805f013e 0x3894570405f8ab2) (w 0x30fa04fc4150caa 0x1f9c6bf4177889a 0x22ec613844d0f36 0x1e7473787d6830f)) (q (w 0x22ec6138671089a 0x19546f988ac83eb 0x2b843bc837b0702 0x8f46bb84150866) (w 0x3e403b87150472 0x177c3538cfb1072 0x279c33342098a36 0x34c450d8609065e))) (q (q (w 0x33ec43684cb1102 0x105c0c384e510c2 0x15942b18dd1082a 0x177c10380b70dda) (w 0x85e31d8e090be6 0xe040fa841d15c1 0x7e404f8d7683eb 0x21e403b87151a36)) (q (w 0x3e428d86a71052 0x1a9c28d80f903ea 0x8242f985df040e 0x17c10b81a90362) (w 0xaac14484dc813f 0x1dc38a82250886 0x20a42ea8089122a 0xe04044c0f910f2)))) (q (q (q (w 0x139407c8ae106f6 0x6c443d84250ac2 0x120404f8a290352 0x27e02f85590d4e) (w 0xc9c2b38dd306cd 0x33ec39d8abf09ca 0x1cca0fac5f30dbe 0x5c1b742099782)) (q (w 0x381210bc3af0752 0xabe41481bb01f2 0x381a0fac5df03e9 0xf2c1a7c2170f8e) (w 0x36d415743b78752 0xedc1c086df10f2 0x2dc215856709ca 0x21ec21286df0d4e))) (q (q (w 0x17c04f852103ea 0x10861db856687a3 0x27c1e885291101 0xabc1128ade87a3) (w 0x17c0d8851b1052 0xf440d4809f0a42 0x27e04f85291102 0x73a0fac1f500bd)) (q (w 0x3543b443d18032 0x1fd423b448581b6 0x1304082851b164a 0x10861c08420892b) (w 0x120c2cf44cb884a 0x27c41f461b8cea 0x19564f188a68c3f 0x81c05b86ed030d)))))) (q (q (q (q (q (w 0x61e2b1856500be 0x158c2728cfb0ca9 0x195604f8055030e 0x4cc51580d51805) (w 0x289c6e88565133a 0x61c4348655115a 0x195604f80550c3e 0x308400a87fb1579)) (q (w 0x1e840968133090e 0x36c06a8ee08cc3 0x33f42d146618cc2 0x198433a84830c36) (w 0x120e3da83b91022 0x107432a80b70841 0x14a402f82070906 0x187c32a85230a4e))) (q (q (w 0x218405b86550996 0x108604f805510f2 0x120e4f181f510f5 0x10941c083b715f9) (w 0x61c05b81f510f6 0x61c29488810c3e 0x2a140828304830f 0x17c35e848110f6)) (q (w 0x61c43c8421013e 0x1d4c54243058c3e 0x1af424183050c76 0x1252182c4210ab2) (w 0x17c2ac86bd0902 0x14846da89b3013e 0x21e421088810dbe 0x6bc1828529030e)))) (q (q (q (w 0x171c459409f8c3e 0xc164f8809e830f 0x170404f41f583ea 0xe840bb8488876f) (w 0x14a453685651ba2 0xedc0fa809f1102 0x34620bbc3050c76 0x212417c85b51bfa)) (q (w 0x27a0fac5b90b8e 0x23344cd430597a6 0x224294834906f6 0x24f4157888109ba) (w 0x3e41128077056e 0x120402a88290a36 0x6c40d4805f0ab2 0x3c84182859902ee))) (q (q (w 0x20ca044c05f060a 0x61a112c5c7122a 0x1af407c822504ee 0x22fc0d881a9040e) (w 0x17c04f808902ee 0x1546c481f4830f 0x2240d788bf030e 0x27c2dc805f02ee)) (q (w 0x2262e088ac80bf 0x295204fc05f10ed 0x141460e883f06d2 0x214c43c88610702) (w 0x2f5c3488bf50e92 0x27c28686a70be6 0x61e1c08a5482ef 0x27c3a48c8b02ed))))) (q (q (q (q (w 0x14340de877682ef 0x39c20fac83f096a 0x85443081ed039a 0xf1443d82a3043a) (w 0x214c03381871486 0x7d405b83811b36 0x2a140bb82bb013e 0x192c1e487b483eb)) (q (w 0x7c414f879b0b76 0x235c1a5834d1bc2 0x1694698866f0076 0xff43058d9f13fa) (w 0x8961c0885b10be 0x10540e38d051175 0x367c66988390cea 0x1a5468042779992))) (q (q (w 0xea42f383690b1a 0x269a157c6a71e1a 0x19d4226844f1682 0x148445d88d116c2) (w 0x10a441c81c70aea 0x18341578415083e 0x143435384b504ee 0x7473842778702)) (q (w 0x87410a841f03da 0x366c03381871486 0x9dc42742af8702 0x2dc45982a3055e) (w 0x1e2c127877284ef 0x334c1e483b9162a 0x16ec1578cc91a62 0x21ec15183fd0c16)))) (q (q (q (w 0x2dc376822504ee 0x7d439e82bb00be 0x27c35e81770bca 0x3c347a18e8082ef) (w 0x5de0bb887883eb 0x89639e8bc11539 0x299213bc6771d75 0x6c1d642af88a6)) (q (w 0x43c1c4848e8577 0xe862278da2860b 0xe26087838913f9 0x16ea1dbc7491715) (w 0x1e6c14f87b50bda 0x169401d81f11bc2 0x34c41c083fd13fa 0x235c1a6834b0c16))) (q (q (w 0x21ec3058d9f0cde 0x151c48c82088843 0x17fc39e891b044a 0x82628686a71a06) (w 0x2202112c2bf1399 0x81c210809f0412 0x22fc0bb809f076e 0x21e40bb809f076e)) (q (w 0x8261b8847c82ef 0x17e0bb805f043d 0x1c3c10fc58b05e9 0x1af41838c08876f) (w 0x3c66089b28843 0x114c1bb8d8d076e 0x1a2c348869908aa 0x12d407f890317b6))))))) (q (q (q (q (q (q (w 0x108428685830d4e 0x108604f805f02ee 0x2b1446a827f0455 0xeda241ca41047e) (w 0x120c00743b78686 0x120e34682c7058a 0x1a9c2868d21076d 0x7640458483013e)) (q (w 0x17546c48a1300be 0x4140bb85830842 0x1d8c3d7405f80be 0x136428f409f8552) (w 0x1144253849a82ef 0x10860d88a82876f 0x2bba241c5dd120d 0x1a0c24d44958c46))) (q (q (w 0x13662e985ac8997 0x2762282cd8d08e9 0x264c23245b589de 0x186e3a289c88bdb) (w 0x187e15185bf0c8d 0x19563af8f570a2d 0x19862a28c5b0ae9 0x2bda375c3cd0bdd)) (q (w 0x16b2395cbc707da 0xc923b8c5af13a2 0x2c72192c6870d1a 0x140465047738e7a) (w 0x1de664883988eef 0x1dee0988ba3075d 0x1af40dc89c31b39 0x39e23d7c9c10a02)))) (q (q (q (w 0x4cc16c803500ba 0x12d443947b7825a 0x1ebe29d87770f5e 0x1e66f78079045d) (w 0x8be1bd86091599 0x164c5ff86950935 0x1ae46c847c18d4a 0x1f9e2a085768fc3)) (q (w 0x1dda3fac67d11fd 0x19f426547778a6e 0x1fe608d81548997 0xaba3fdc5411e1d) (w 0x16f471042af8a0e 0x18b41c68d1e904b 0x2aac63884889063 0x20ee14c8ba69067))) (q (q (w 0xcac6e4483d835e 0x14fc76e48598666 0x1b7c3a9485b8d72 0x136242fc70d0e1e) (w 0x384a26cc6b30b06 0x11d2431cf4d009e 0x207a434cd8d0a16 0x1764795481f866a)) (q (w 0x78c56889fe9187 0x23e627483b891c7 0x119401a80171609 0x23fe096813308d2) (w 0x245635781051855 0x246634686990935 0x246e43a80b710e5 0x17c2493c4291905))))) (q (q (q (q (w 0x215a2f8c3fb101e 0x174c2c9493d8a52 0x1f43048d5692eb 0x1b5c36a8e1c9327) (w 0x113429688ba933b 0x26be01289ae934f 0x724339816b0b21 0x270619882df05b2)) (q (w 0x272605b805f1109 0x27e24e6c54f163d 0x17cc50849d18bba 0x27b621b8cc693cf) (w 0x27e622684c70911 0x85a0f4c3cb03d1 0xf3c6fb46438c86 0x1b3e36785309423))) (q (q (w 0x35b23f0c53f0fc1 0x14746354a298dbe 0x102c2088d528a3b 0x3b22208c1a50d72) (w 0x112c2324a5581b2 0xffc1cc4a6581b2 0xdac2f488ca94db 0x19cc37782d89197)) (q (w 0x2a0e28784768ddf 0x2a7a544c53f1529 0x174c53d85af1e02 0x15da54ec6b30d3e) (w 0x13fc2bb4abd87ae 0x24562878914957f 0x1d94226852d1825 0x36c06f80d509ea)))) (q (q (q (w 0x33141cb4ac38fd6 0x12bc08d8954958b 0x2b362a984a492ab 0x267449884eb0ded) (w 0x13cc4654adf8bd6 0x2bbe28784749197 0x18da57bc4a717c9 0xa162d985ad050a)) (q (w 0x11d258ec4a917a9 0x2140c14b1f894e 0x2ace0698ab296c3 0x2a82577c6a115dd) (w 0x12cc5774aa184b2 0x1134742848895df 0x1094291856096eb 0x2a0e25a8a829713))) (q (q (w 0x3242371c6af0dc5 0x19c42464b8b8a6e 0x2dc63728b70891b 0x2e3676786111555) (w 0x299a3adc0d50eb5 0x28d416e4a678e82 0x28d627788b885bb 0x1aa434986ff05e1)) (q (w 0x259603689648dff 0x159a2c4c68b0b11 0x2e9e20e8ba389e2 0x61a24ac38d0929) (w 0x17d42c641878b8a 0xa8c71b4bc18bba 0x123e293848e978f 0x1144017802b1639)))))) (q (q (q (q (q (w 0x363428c8474963b 0x2f5e2a88d8c97ab 0x128426a84071b19 0x128635d84511762) (w 0x1aec2d6840d0935 0x1024206849c97cb 0x15c01d8130881b 0x300e033877a97ff)) (q (w 0x2a2a025c04b1751 0x2eaa545c6bb071a 0x142c73b4bab8d5e 0x93c12483668a17) (w 0x2eae22a8baa9827 0x392260ec26f16f1 0x2dac1e04c2b8b9a 0x97e0da825e987f))) (q (q (w 0x2eca62dc8fb02a1 0xc5c0c64bb38126 0xf141b74317830a 0x2b6e3a58ada98d7) (w 0x2702638c53719dd 0x25342dc8c8b86d2 0x160c4ba4ca1800e 0x12c44bb49758d3e)) (q (w 0x33162a58d8c92ef 0x2e12663c50708f1 0x3e45414cd586ee 0x137413c8f3e9507) (w 0xb7a26ec0930aae 0x31a66ec2450486 0x37e2063c5831bd6 0x9446c4cdf8a82)))) (q (q (q (w 0x2a0c5fb815708f2 0x2d1a46cc1c30a1e 0x2db42b34b478e86 0xdc46474ceb89de) (w 0x33c625c8ada991f 0xc02679c0f502a1 0x33de36286c70962 0x18e267cc09b06a9)) (q (w 0x2ccc5d8463996d6 0x33f62128cd29667 0x15e2680c42f12b5 0x102c72f4d039a86) (w 0x164c1ef89ae9a0b 0x1bf24d7c1db0b1e 0x154466246fd8d3e 0x172c14d864c998b))) (q (q (w 0x2a6e34f8a9a8537 0x2b1268cc6091555 0x160c26c85af009e 0x282a26cc6b30ba6) (w 0x13e2d685af009e 0x342067c0cf1361 0x21a41e040d18592 0x136c34d42c98d56)) (q (w 0x30e06180c5093e 0x135c25080c90d35 0x1144061847908f6 0x30e2c186bb0d56) (w 0x34ba064c6bb0929 0x12866c684958bea 0x2e2c23c8c391b4d 0x2a2c16484ff18e2))))) (q (q (q (q (w 0xb2635d86ab08a2 0xf0226bc00b0185 0x33427144db97aa 0x11ee6c6847a90d3) (w 0xe62164c4a70591 0x1d7a4d8cbc9199e 0x126a505c05d00ae 0xe5a562c4510956)) (q (w 0x33ba5e4cf4d10c6 0x236c4674bd58236 0x31fa467c40307fe 0x1a7c64686c50bba) (w 0x12c45ea4c398d62 0x2f7c37c4bd58d6a 0x346e3e3821697bf 0xe563f0839510b5))) (q (q (w 0x2ce23b9c53f0ee5 0x2ce6313854f0d72 0x24940d2815f128d 0xdac4b64d1f836a) (w 0x3262e880c892db 0xea253eca7d0e39 0x14ac20b871907e6 0x350e03580ac9a43)) (q (w 0xea41d880390715 0x14ac20b85608717 0x354e6908b049a97 0x2bc262fc39318bd) (w 0x40c4734af181fa 0x325c6d38c7491cf 0x35a664b88e698eb 0x2ca45638db1033d)))) (q (q (q (w 0x2b1e0db81210126 0x237a6b6c24506c9 0x31ac1d641ad835a 0x24c05848df875e) (w 0x2eb63728bac98d7 0x2d3635583771699 0x2ee26bcca0b0261 0xa244d14bb98e76)) (q (w 0x268e36f87311a66 0x12a461d8c751731 0x1cec4d14c3b88a2 0x4846534c758d4e) (w 0xa261448636994f 0x34ce2c185d51425 0x35fe01483e106f1 0x1caa3adc0db0eb5))) (q (q (w 0x95413d43eb87d6 0x19cc40f42558626 0x101c5ce427b943e 0x5340184313872e) (w 0x13f41da84f68e57 0x13f61758a4689ef 0x30025cecd470b1d 0x19c62e4c018d5a)) (q (w 0x276e22b89da98bb 0xbd26c0c1010061 0x360e35681df0682 0x2dc63168b710781) (w 0x361e3558d8d0b19 0x36346c38c9f12e9 0x305a64fc5d30b06 0x26621f0c3e507c2)))))))) (q (q (q (q (q (q (q (w 0x9b431f83f7098e 0xf3c1b0871d0e36 0xcc44bd86d3123e 0x9ac1e4893087cb) (w 0x2cfc1b383630df2 0x36544f3471d967a 0x295a59ec5f31a5e 0x196c62785af03f2)) (q (w 0x160c35681d9148e 0x265a627c5d905f2 0x25ec37a81f3079e 0x1b4c37b84c70da6) (w 0x7ce57988c507ee 0x265e34786e71ed5 0x21c2063c5d3018d 0x1ab43b048718232))) (q (q (w 0x714624476185da 0x30d63558c349893 0x3752544c6b91511 0x37442b1856509d2) (w 0xd8412486f49b2b 0xf246a84d998666 0x2aaa6a8c1e913ae 0x368e4628d9d84ea)) (q (w 0x25da6c4c5d51b11 0x166406349778d6a 0x2f562a58bd4818f 0x23aa482c1c11209) (w 0x1d1c2c248eb8e8e 0x41e08388e28b0b 0x2f02471c4571715 0x114457b4b8b8d3e)))) (q (q (q (w 0x233e2a788ce95ef 0x10425e0c69f1849 0x1a1c46144118aaa 0x30960818cd49187) (w 0x29225f2c38d17c9 0x160c54e4a498b7a 0x147636f851c953b 0x301a247c37d091d)) (q (w 0x31cc5ee4c0781aa 0x1906320864297bb 0x249a0fac5cb03e9 0x172c6414643840e) (w 0x213406f886e924f 0xda42308a7090df 0x9640c64a718662 0xc5a641cd0f062e))) (q (q (w 0x25aa66accb71be2 0x1dc24b5c5030a76 0x369e33385af04f2 0x31be3a186e518dd) (w 0x16ba6d5c3330539 0x1adc3478a0504f2 0x31bc68089f484f3 0x34063a185b90c42)) (q (w 0x19b421a8bc506f1 0xacc2fb853303aa 0x16e411c8d0117ea 0x242c39945338e86) (w 0x117c29985470e86 0x14cc4854bc5800e 0x32f25fac00708be 0x18a411f81690a06))))) (q (q (q (q (w 0x1a2c5e286270782 0x117c2998bf515ea 0x5a63a180070a8e 0x15e42b981bd097d) (w 0x1d0c21a84810d7a 0x144c22f854702d2 0x5a600389f102d2 0x3842299ce170cf5)) (q (w 0x160c356808b03b2 0x3834695894c978b 0x3aac774852d0772 0x1c2dc84471066) (w 0x2dc43f82c10ce6 0x1f4a5fac1fb0066 0x1f746ff88330a5a 0x21fc3698eab0cf6))) (q (q (w 0x111c05b888117ea 0x7ec2cc80070b72 0x117c5e2886102d2 0x244400480070b72) (w 0x34dc2f747dd800e 0x34ac32a880f13ae 0x195636980e101b2 0x347429980c11c19)) (q (w 0x2534232839d09d6 0x3060038eab088e 0x20641dc852d14f9 0x57c4f08666873b) (w 0x68420a80a70b2e 0xd241d581b3034a 0x29c42f385ef1826 0x250c48f83e51942)))) (q (q (q (w 0x42c00385cd0b72 0x1e2c41f85211a3a 0x1ecc402863b073a 0x122429686d31d56) (w 0x97a053c4471dd2 0x2f1443082d112e6 0x34c0a78075001e 0x97c00741b388be)) (q (w 0x6cc23284e51c56 0x156441f81bd014e 0x1f7453080070b72 0x14cc2908d1d0216) (w 0x3aac77484890a5a 0x244422385990da6 0x347401a8881000e 0x3472053c1690706))) (q (q (w 0x29e053810f0706 0x111c77486d30181 0x30476a839c8183 0x3aac2238ee90b32) (w 0x29c530863b0da6 0x8c20d9c1691102 0x313c2c780250ca6 0x1ab404581d9178a)) (q (w 0x5a444042d18b06 0x21844a182d082d3 0x30432a8911107e 0x166431d85b908be) (w 0x111c77480070b9a 0x29c0b486d31d56 0x2dc43f8a610366 0x1bda053c00717a6)))))) (q (q (q (q (q (w 0x3a72060c6d5098e 0x12cc5334169883a 0x14fc64841b38a1e 0x1d2461642d18d72) (w 0x3c60788cb28707 0x78c0ec84e11b4d 0x34bc28485830d76 0x326a1cec6ad0ba2)) (q (w 0x2af455643ab8bba 0x11466f44e18a82 0x12bc0de802102aa 0x221a2cbc11b12aa) (w 0x1912329c0b700be 0x133436746558be2 0x10c429e85748f17 0x1f761f88ee68863))) (q (q (w 0xfbe1f783ed1555 0x1692419c9cb1181 0x23c213ac26f04ea 0x1b22488c54d036a) (w 0x14ec55f46c985fa 0x2786467857a92e7 0x30ea3bcc7790995 0x5846664a618a1e)) (q (w 0xeec0048f06957b 0x2afe2c182851752 0x2fd6372854d0e61 0xc5a58acf3b1629) (w 0x305c2c78d7f03aa 0xc5e2c1869f19aa 0x2a9e5788699154d 0x2bc622984ff1205)))) (q (q (q (w 0xfc4616c4c710d9 0x21c60dd8870989f 0x35125d0c67f1741 0x112c7064ca18d06) (w 0x32ce23484650892 0x12bc08b845911e5 0x333628d8b5c997b 0x337e27584f30fbd)) (q (w 0x24be096892f0265 0x148c1dc841b1745 0x368a20dce890a4e 0x1e643254ba38a52) (w 0x169c1d747998ac2 0x204440987b51416 0xe6454c45a78c3a 0x34060d78a929027))) (q (q (w 0x10125aac37d16a9 0x19fc3964405856a 0xeae34f83aa9a3b 0x147a3bcc6830ef1) (w 0x2d5a6a2c3bb077e 0xc4c5d44da381a6 0x36c620b85649b4f 0x390a6e5c33d0ed1)) (q (w 0x374e40783b90bde 0x14226eacc131ca1 0x173452145098d56 0x5f6042817c9487) (w 0x28464bd8a111ca1 0x361a4e9c6a513a5 0x1b7c3aa46038c06 0x376e6bf82649baf))))) (q (q (q (q (w 0x1c3a6eec0f5122d 0xfac1dc46858d0a 0x378e38e85669bbf 0xd94134826d0b49) (w 0xf243794de584ea 0xd3a6f5c4f10ac2 0x17ac14d4def8ab6 0x37ce02e83b08537)) (q (w 0x19fc37482cf1e51 0x143c62342cf8b06 0x17a462986f4988f 0x1d46794c53883e) (w 0x31e408d8b330606 0x2eb61df8bac99e7 0x8da6fccb0508cd 0xf2c51042378a86))) (q (q (w 0x160c2e88c009443 0x2b3c68982ec9bfb 0x1dc1814d138d5e 0x8fa702c15102a6) (w 0x141c5224e098632 0x242c2aa81a28a0f 0x24c462b8a3c948b 0x3846462871b07ee)) (q (w 0x385e49882971479 0x2a9a70cc11d18bd 0x4de357813f026e 0x31a09fc5491759) (w 0x14ec55e40c78c42 0x2a9e1968b2e8a77 0x2af635c854919dd 0x2cbe4278e1b111d)))) (q (q (q (w 0x33be44d80a7111d 0x386e44980a7110d 0x3944710c24d05bd 0x194c4494e25866a) (w 0x27264e488908ca7 0x176c4ba8473148d 0x38ae55a85830d3e 0x1d2c065899310ed)) (q (w 0x32e54d85830b32 0xda4239894d10e5 0x34719494d81a6 0x133c25c82850212) (w 0x21cc16e84ef10ee 0x160c2ed86b301a6 0x622142c861156a 0x1c941918315036e))) (q (q (w 0x23a403e8f6b1052 0x11b441f88770ea2 0xf8c14284b70966 0x305c4d68cb70776) (w 0xcc4065887b129a 0x1a7c2ed86b310fe 0x2a6c55a88750b06 0x21840ea802b0392)) (q (w 0x152142ce2b03b2 0x764142891b096e 0xa1643a8ab51c56 0x7241758e3d10c1) (w 0xb76069847312ea 0x864084800d0495 0x160c34f8a470056 0x92e16e81490ba6))))))) (q (q (q (q (q (q (w 0x8e40068d650ee1 0x1acc01581e50212 0x92c52385d30b06 0x5242e985830d3e) (w 0x1a7c24084fd05ba 0x42616e85d30b06 0xbac125ca5310c1 0x21d42568a4710ee)) (q (w 0x20fc16e88730212 0x174c2c1869f0292 0x109c6dc887e8213 0x18dc64d88771322) (w 0x2ec441485210e4e 0x50c0a28135016a 0xeec1ee83d50602 0x9743b88a3106f2))) (q (q (w 0x343c0f2823904a6 0x1a7c3598a470056 0x21cc64685d30b06 0x2204369891e826b) (w 0x1a7c0ea858f0bce 0x174c2c18a1310fe 0x50e55a82fb10c2 0xb9423c84e50df1)) (q (w 0x294c4398453186a 0x2f2c39088770782 0xcc40a18f011272 0x163c43f85e707be) (w 0x8ec0ea8a1312ea 0x174c2c1869f0d66 0xbec4308d11191a 0xdc43034143956a)))) (q (q (q (w 0x160c34f89750b1e 0x5e441441458ba6 0x30ec1cb88e90092 0x181c1ec83e308ee) (w 0x21cc198887b0b16 0x526430887f14a6 0xc8c4f984e509c5 0x29ec0a48d8708a6)) (q (w 0x51410c82230442 0x21fc0d78a5310e6 0x3dac5e5872710ee 0x3c044868939132e) (w 0x174c2c1869f0d66 0xbec4308d11191a 0x52643d8143156a 0x13fc2298d6f08f1))) (q (q (w 0x32343a881c90d3e 0x2ad417d88610662 0x361a0bcc14910fe 0x21fc369817902d6) (w 0x52444082fb10c2 0x8642d78a7b0812 0x160c35985d3156a 0x380c661800e82d7)) (q (w 0x160c0b5805510ea 0x2ad417d82ff0ba6 0x31434d416b9b12 0x380c2288b99001e) (w 0x1bec380805510ea 0x36240b5858f028a 0x174c2c1869f0d66 0x2ad417d82ff191a))))) (q (q (q (q (w 0x63c20640c58286 0x63406689db0782 0xde401680290316 0x1c0c380887700fa) (w 0xf7c30387471236 0x1a7c35989750b1e 0x50c64685d30b06 0xa655a82fb018a)) (q (w 0x1bec34d82bd05b5 0x1e24414402d90c2 0x28c46bf80af0287 0x3c4bf8459005a) (w 0x246c43b8e03035e 0x3444646869f0e8e 0x31443982ff0faa 0x88c0ed81c905f6))) (q (q (w 0x2a7c14584090442 0x8642d7814914f6 0x1acc2e98ab50052 0x38f443f41498b06) (w 0x1f5401481c90292 0x218417f80c510e6 0x1a6a014cab505f6 0x72416784531c8a)) (q (w 0x188c439858f1b0e 0xcc403e8a530c9e 0x1d143a5887f10ee 0xbec68888610052) (w 0x174c2c1869f0d66 0x512014cab5191a 0x355c44040c583ca 0x2ad409283008293)))) (q (q (q (w 0x2864546416b8052 0x98a0bcc8610662 0x63e464858f04c2 0x69c0698179036a) (w 0xcc4439813b09de 0xf0209dc87f10c2 0x346d341798c06 0x5e422987250596)) (q (w 0x1ca439085830476 0x181c1f18ce0801b 0x4ec0068a8d018a 0x1acc3a889390e42) (w 0x1f40148c8d0d3e 0x5ac41f85d30b06 0x1cfc0a4400d90ee 0x21dc03e8609001a))) (q (q (w 0x21d464685d30b06 0x320c2c7400d90fe 0x70c28780f919aa 0x1dc454f8abe818b) (w 0x174c2c1869f0d66 0x4ee64687410e96 0x181c1f180cf0311 0x8e41a38a8d196e)) (q (w 0xc040e180c50276 0x1acc006874b0e82 0x32342e985830d3e 0x632006c029156a) (w 0x25d417580c585ce 0x32dc30383e307be 0x6e46bf818c819f 0x4ec28983788277)))))) (q (q (q (q (q (w 0x163c01782eb05ce 0x174c2c1869f1462 0x38b463e413b956a 0x8e43b88a9d0c6e) (w 0x1acc0dc813b019e 0x2ad401485d30b06 0x33e0068c8d0e82 0x214c0678f9110ed)) (q (w 0xd52067c87b0052 0x330405085450096 0x3c22983c10722 0x323c75980f108f2) (w 0x1d040dc81050a1e 0x1a7c3598f9110ee 0x214c64685d30b06 0x3443d80cf0052))) (q (q (w 0x11e42298d868143 0x163c272887305d6 0x193c311856314c6 0x21dc294807d035e) (w 0x28439f874b1102 0x21d400682cd1306 0x2ad42e985830d3e 0x317a006c87f191a)) (q (w 0x327a025c3930096 0x30c1e08d8d1756 0x11440258be5001e 0x1acc2c185d30052) (w 0x12c58e89fe8097 0x2a72025c5d30b06 0x3e4411c887703fe 0xf7c429887b0c0e)))) (q (q (q (w 0x160c34f858f12ea 0x21da050c0290ba6 0x160c3a5864f00fa 0x163c05080c38ba6) (w 0x174c0048c8d0d3e 0x33f443b40a18b06 0x30c43d85cb153a 0x78c34f81e1151a)) (q (w 0x18244298c8d0142 0x174c0048ba90406 0x33e01486b30b06 0x2bc41482a50c8d) (w 0x1824067827f0516 0x172c2f380270046 0x181c1ec885310f6 0x7845468c8d0186))) (q (q (w 0x160c2e980290d3e 0x283a067c0a103c6 0x1dc41a382a318ee 0x21ec30383e3019e) (w 0x9c4308a8d0186 0x2840f181e10056 0x174c2c1869f0d66 0x21fc0148853191a)) (q (w 0x286143800e8057 0x1dc42d7887703fa 0x174c2c186b300fa 0x30e0158029001a) (w 0xac64687271665 0x282067c00d0186 0x33c55f87510726 0x32342e9869f0d66))))) (q (q (q (q (w 0x3431d802b0096 0x64459940a18052 0xc0417582e7019f 0x281c067413b824a) (w 0x4ec4c182cd026a 0x163c6bf837907ba 0x28443d864f1462 0x34025802b0186)) (q (w 0x32342e985830d3e 0x214a006c029156a 0x21ec014802b9f22 0x32343a388770e8a) (w 0xbec015400d801a 0x15430d887b1812 0x3425b84a910ea 0x8f416589da8053))) (q (q (w 0x2ea44ca8a9f0782 0x160c6db800b0012 0x8e4546400b9236 0x2c1dd85ff0c6e) (w 0x2cf462a400b8b06 0x2b8a025cd331186 0x174c2c1807d0c62 0x25642498a7a8143)) (q (w 0x115c18a80cd1482 0x1c1c2ff83c113b6 0x160c34f86b30e16 0x20a2061cd33001a) (w 0x2bc19380cd91d2 0x25e42ff82230e1a 0x345c1e0828b07c2 0x30c36f86e10c6e)))) (q (q (q (w 0x1f42ac80a112fe 0x34258883f0b06 0x33dc025887b1536 0xa448d85d30d66) (w 0x12c43d8cd10d3e 0x174c34f86b319ee 0x246c258883f035e 0x11a2025c029001a)) (q (w 0x28627287011466 0x76c00784590059 0x1f5460b89750392 0x1ce40058e0310e6) (w 0x1f4258804b0e8a 0x1acc34f800d0ab2 0xa448d85d30b06 0x8b40af8a40805b))) (q (q (w 0xde4713818b004a 0x34cc2ff87030b16 0x6dc05840af9afe 0x9fc145807912fe) (w 0x2bc69481f90c62 0x380c050802d1afe 0x1d1439c800b1a66 0x1acc3ea804b0d86)) (q (w 0x160c03e85590d3e 0x246c25888730ba6 0x21ea005c00d0052 0x160c3a28cd70056) (w 0xb600580291236 0x2f02025cf9110f5 0x254c429804b167a 0x1acc014800b005a))))))))) (q (q (q (q (q (q (q (q (w 0x246a005c5d30d3e 0x2c43b84b3095a 0x295c55d400b801a 0x6e426c8625047e) (w 0xc0460081090e96 0x160c2e9869f14ea 0x12e4256800b10fe 0x19aa014c00d10ee)) (q (w 0xf8c60f402d809e 0x163c1ee8d46809f 0xb4311804f1462 0x1acc18080290ad6) (w 0x3425984b90ba6 0x1a7c43b8a750e96 0x78c54640298b06 0x26b430383790b1e))) (q (q (w 0x8e40fe83970776 0x160c3b885af0b5a 0x7146bf80c4809f 0x179c4148a310b1e) (w 0x160c15186471992 0x1824429887b0b96 0x12cc2568029009e 0x1acc34f85d310ee)) (q (w 0x21fc0068a9b0212 0x21dc25c83010016 0x21ca03cc00d1536 0x28c2050c4e51246) (w 0x191c2f38513173a 0x160c03c80a10546 0x21ec2e588750972 0xa4027860910a6)))) (q (q (q (w 0x3443b84b3095a 0x1acc34f85d30016 0x13602681a480f3 0x2a7c1448e330516) (w 0x15a42b88abf0812 0xa402780790e82 0x2c2e9869f0d66 0x3443b84b3095a)) (q (w 0xa145e283168053 0x1b0c2b8856d135e 0x2c2e985830d3e 0x3443b84b3095a) (w 0x71418b404f8052 0x23a40d3882909ca 0x42443087d50662 0x21ec0278a9b12a6))) (q (q (w 0x2c43f85d30d66 0x12e441f84b310e6 0x13e014800d10ee 0x1ed426c852f1a31) (w 0x13cc27588030372 0x23452785cf09ca 0x175c4a9888110c2 0x81c027863b0e96)) (q (w 0x21cc41f88750052 0x21dc25984b9095a 0x160c35985990d7a 0x2c43f800d0ba6) (w 0x254c1258d108053 0x21fc2e986b31536 0x34b2027c0290016 0xda40ec88610662))))) (q (q (q (q (w 0x1a7c3278a310b1e 0xa403e800b10fe 0x1e602785d30b06 0xcc445a8a19182d) (w 0x21fc2778bc510c2 0x13c36189af0052 0x160c34f800b001a 0x13e43980790ba6)) (q (w 0x21fa03cca53107d 0x1f4304800b0292 0x21d42e985830052 0x236006804f0952) (w 0x3c22a820908b5 0xa3c153882912ca 0x362437c84e506ce 0x11ac43487248143))) (q (q (w 0x179c5188d8708e2 0x1a7c43083310142 0x20fc0d7800b10fe 0x24e42548285096e) (w 0x160c03e87210e4e 0x2346c2887b0ba6 0x3402780290d86 0x163c13081448143)) (q (w 0x37a405081d91d2e 0x1b0c142808d1b0a 0x2c2e985830d3e 0x236006804f0952) (w 0x3352050c0db1cd1 0x13941538829036e 0x6bc43d86f906ce 0x179c43f88610662)))) (q (q (q (w 0x2bc2eb8148815f 0xc6c5fa40af90fe 0x355c4408f6b16e2 0x86453d84090782) (w 0x28c42c7837103aa 0x2a6c4a98109015e 0x12a441f8875011a 0x1a7c359804f096e)) (q (w 0x1824005887f001a 0x174c2c1802900fa 0xa443d802b009f 0x23638980c70057) (w 0xa42e985831325 0x2c43f808d1102 0x20fc5298872815f 0x2bc43a84b10952))) (q (q (w 0x2c43f800d10c2 0x57c46940af8052 0x125409980d30672 0x8fc16289710782) (w 0xac31186251802 0x12c441f8067035e 0x1f4006869f0d66 0x214c2e985830052)) (q (w 0x32a015c0af009e 0x30e005887f0ba6 0xbf40618d7d10f5 0x18242ac800d097a) (w 0x174c2c1802900fa 0x21d4057804f10a6 0x26e444040af8056 0x20fc0d7804b0bae)))))) (q (q (q (q (q (w 0xa400680af096e 0x21d402788530b06 0x2340a4402b8056 0x13bc43984a910ea) (w 0x2c43f800d0056 0x160c014807d0c12 0xca4388400b8ba6 0x19c0d78a6a801b)) (q (w 0xae1a48a028053 0x12e16c80d51bb1 0x10f2027ca7114b9 0x1534478407d8806) (w 0x2be1ba83c0811b 0x30e6b982e3001d 0x31606d80d51b95 0x1f2063cb931611))) (q (q (w 0x10dc2be407d87b6 0x3c0908c5e8197 0x42619983fa819f 0xee4062c0c5125d) (w 0x15946e884e9082e 0x123c3eb41358ac6 0x4ee06a81291416 0x6320a2c92f0835)) (q (w 0x356c43f414994ae 0x5dc0c1416b816e 0xb1c07982f482ef 0x5446ee8be682f3) (w 0x114425484748317 0x30dc0a941e18d42 0x80e1538cf483fb 0x2cca104c5e71b0d)))) (q (q (q (w 0x13c0d342218aa6 0xf02027c4ef0662 0x47400742239386 0x8f635186c88477) (w 0x2ec211dc23b1761 0x331a11dc23b022e 0x6ec6a1424b88a6 0x2fc42d581fc84a7)) (q (w 0x30b42b241fd8376 0x98e39c89a284c3 0x68e04c83530345 0x68c5858a5716c1) (w 0x2c2a077c0ef02ba 0x60e0d18183010a 0x87e34c846f043d 0x1b3a065c1c50195))) (q (q (w 0x184470e427f8db2 0xa2650b88b0850b 0xf02145c4370af1 0x32c2bb8d7b0a72) (w 0xcd407186f48197 0x132c1fc877881c7 0xb2e29f82bd8cfe 0x166a167c2fb10c1)) (q (w 0xb76323864d078e 0x3c2171c1c30af5 0x47c24f42e58a1e 0x1d1c36242f588b2) (w 0x33443d42fb8d3a 0xbf635a8a98819b 0x59e22b854b02cd 0x2b6a18ac3d50cd9))))) (q (q (q (q (w 0x14e45d643178966 0x85a18dc00b0d62 0x14640f043478bd2 0xe5e6628c3a86eb) (w 0x273a1ddc37711ed 0xf1e39686690da2 0xf6e07c84ab02a5 0x4ba1f0c5551a75)) (q (w 0x35d21fcc05d01b6 0x11453644098cfe 0x341404281230156 0x10f66ea8ea8886f) (w 0x1c7222dc93f1699 0x393448f446d8182 0x2454430446f8662 0x11ce082886088e3))) (q (q (w 0x2e4223ac7410479 0x149c6d844938aa6 0x14641b884768997 0x3de07b8860899f) (w 0x1be226cc331034d 0x6ec48b44e38bd2 0x152e31383c089fb 0x15a61df85491361)) (q (w 0x21822cdc11f11dd 0x4ec09842c7858e 0x132c1dc413b825a 0x30347b682d88b57) (w 0x173e1b1836704d6 0x38a2e9c4e90ac5 0x366c50545d78cf2 0x180e39f8c648bb7)))) (q (q (q (w 0x672082c1050291 0x2bea0a4c16f04aa 0x1aac250461b8cfe 0x184c59a864a8943) (w 0x18c612685ba8c47 0xd9c48f82431c99 0xec231bc32f1826 0x2182334ca21083e)) (q (w 0x774430433f867e 0x74e0e9886083bb 0x2182177c2ef10c1 0xbdc43042f385e6) (w 0xbc6178886085ef 0x218207fc0ff10c1 0x1ab443042ed85da 0x40608088608d47))) (q (q (w 0x2182075c0eb10c1 0x3ec43040f381e6 0xba6174886081f7 0x2182175c2eb10c1) (w 0x1abc43046a98d52 0xbe617c88608d5b 0x21820ebc1d710c1 0xb1443042e185c2)) (q (w 0xce619c8860858b 0x218219dc33b10c1 0x77c43041d983b2 0x78e0f1886083bf) (w 0xc0a180c2cd0601 0xb340f24303859a 0xb9e173886083cb 0x21821a1c34310c1))))))) (q (q (q (q (q (q (w 0x23f443043418682 0x1ace52b88608d5f 0x2182361c73510c1 0x29cc43046c58f86) (w 0x1c2e4d988608d93 0x218238ec86510c1 0x2b444304721959e 0x1c9e59288608e4b)) (q (w 0x218239acb0f10c1 0x2d9c43047719412 0x1ed65ae88608f13 0x21823e1cb3b10c1) (w 0x240c43047d59836 0x1dae3b588609007 0x21823d6c7ad10c1 0x357c43048659a2a))) (q (q (w 0x22d6781886090d3 0x2182461ca8510c1 0x259c43048c9926e 0x23c61668b9691a7) (w 0x2182045c08b10c1 0x1ef443048fd9616 0x240e72588608f7b 0x218232dc65b10c1)) (q (w 0x3024430490d956e 0x245e6a48860922b 0x2182491c93510c1 0xb3402a4107820e) (w 0x24be4bb886080ab 0x2182371c6e310c1 0xb3443746ff8dfe 0x24d66c0886090df)))) (q (q (q (w 0x218249bcc0110c1 0x1d8443049399b06 0x25361668cd48ec3 0x21824a9caf110c1) (w 0x2e84430439d873a 0x2596666886092b3 0x33ca4b3cca110c1 0xb347024975859a)) (q (w 0x25de6898860859b 0x21820bcc17910c1 0x37f44304137826e 0x8f611e886092ff) (w 0x21820fec1fd10c1 0x60c43040ef81de 0x87e10f88608307 0x21824c8cb2310c1))) (q (q (w 0x414430447588ea 0x119c33c8658820b 0x218600b80150cb3 0x264e445800b110d) (w 0x15e24cac4af0ad1 0x8522b9c5730296 0x1b3a4cbc5c9054a 0x1b4c38d88c507ee)) (q (w 0xfbc3ee83ae935f 0x3847ac82de9363 0x79c11785909367 0x179c32583af0d02) (w 0x190c10983690392 0x2ae44cb87230852 0x18ec35e82a500ca 0xeba117c2070b8e))))) (q (q (q (q (w 0x2e12152c2131562 0x72c16f468181ea 0x72461588548e47 0x160c6c385950baa) (w 0x18fc44986ab06e2 0x39445558acb0bce 0xf542c848558782 0x24a24cbc5f50cda)) (q (w 0x2cd4746492981b6 0x37ec3238e850612 0x3a8c5558af31ca2 0x375c39949db8da6) (w 0x224a503c6b70e6e 0x1a6a504c993016e 0x23f2509c6e7058a 0x1f9250cc6b31502))) (q (q (w 0x1412519c2c50672 0x141625384510d56 0x2362520c7250b25 0x1ae45be48d9896a) (w 0x426195810894af 0x1aca536c5531c8d 0x3d4a0c1c1830346 0x138a0d1c5eb1c82)) (q (w 0x140c62444e389e2 0x3f43c045398a72 0x29c60dc8dbe8f03 0x1f5a1c1c5f30705) (w 0x36c093875f1ba2 0x29d605b887e94e7 0x25d253dc4570a75 0x25d6257800b0a82)))) (q (q (q (w 0x2a0633e868d05e5 0x3d024f0c53f13c1 0x46c2524a858396 0x2a661e785ee951b) (w 0x2a6e19886f7123e 0x24c254ec2a31cb9 0x2a0411e4a9f969e 0x312a2c4c5891302)) (q (w 0x1e944e54ab189de 0x1b7c383870912ba 0x10943058cd28e0f 0x29e412a8664956b) (w 0x29e631489ca84ab 0x30924eac2c713a9 0x3a2a55bc1e300e2 0x82a54cc2351532))) (q (q (w 0x14344e4420b8526 0x114e22983c09393 0x2aee2fb81df0b21 0x122255fc68916f5) (w 0x149c306838713f6 0x10f621e836293f7 0x1de2250c4a10781 0x1d0c62c47798cfa)) (q (w 0x2b4601c8768959f 0x2b6e19f81dd0fc9 0x2daa578c1df0fc9 0x2a7a57dc86500fe) (w 0x13c4274824916a2 0x247c0d7876d06ce 0x2a7e369833112f6 0x255a585c5250ba5)))))) (q (q (q (q (q (w 0x28f43b18b931b3a 0x17bc6a58805101a 0x139462249578de2 0x93e1278956961f) (w 0x98a4abc519176d 0xfc6f042638d62 0x2c8e1948a5e963b 0x275c6f58309049d)) (q (w 0x1b4c4628ebd09de 0x24c435f8b72849f 0x2cee06f88c6964b 0xcc406f8c8b1cb1) (w 0x29ee3728a7a96bb 0x63256fcadf1ca1 0x364a5b0c07f0202 0x10643224b67884a))) (q (q (w 0xda40e4865896d7 0x196606f858d0b1e 0x2dc6035811d029d 0x12b417e88e30731) (w 0x370475b42fd8d6a 0xea25b9c60b0c46 0xd8a5bdc36b083a 0xfdc73f4b7d9ada)) (q (w 0x3ada5c8ca3d1972 0x14d2134cb3504d2 0xefc17e4b9789da 0x186457942fd8016) (w 0x158414b8ece9733 0x1ecc40784170bde 0x73c3c687970ec6 0x2fec4b68c4b0b72)))) (q (q (q (w 0x19c436a86d7009e 0x136407083311d7a 0x2e863398d3c973b 0x2e761988ebd173a) (w 0x5de6bf83dd02ed 0x112c01c80e10fa1 0x2dec2348b070716 0xf76212836b12da)) (q (w 0x362a3e8ca551965 0xf1447f496d8686 0xcc42364a5588d2 0x263c3f2446d87da) (w 0x32cc1f483c0931f 0x140627285110a02 0x252a22ec5cd08b9 0x15144de45118a22))) (q (q (w 0x1cc036800e8a8b 0x40c22d494b90a6 0x21c5d981e488b7 0x249c33e822e937b) (w 0x3722493c2070d7a 0x2b2c7518e7f069a 0x1b4c50f860b195a 0x1f5c3ef8d1a96f7)) (q (w 0x185c29783f49753 0x1d4c46143f587de 0x2eb62398aed1757 0xcac59f846114bd) (w 0x2ece27283c69763 0xec41d4801315a1 0x4c01c8dae95a3 0x21ca009c3b10752))))) (q (q (q (q (w 0x2dc44d4bb7974a 0x3d2c2d940b7911e 0x275c44045b38b5e 0x5dc0c64bc190fe) (w 0x2f16053887482ef 0x2f9e43b8bcb90e6 0x2f861e080af17c1 0x1cae38e81e30e55)) (q (w 0x214a600c03d1625 0x2fd46cb4c0983b2 0x1ce435886df0e5e 0x2fd62148f148e5f) (w 0x2dda0b9c09902e5 0xee421e8109166a 0x6c42118b0b0fa6 0x8c4429443d8da6))) (q (q (w 0x3ac16382f28463 0x219e212886681d7 0x29b2585cb03047d 0x24ee08e893b008a) (w 0x21fc357873b18c1 0x24ee49d8874982f 0x306e0b485350ac5 0x69405982b51215)) (q (w 0x293420a88350126 0x13bc43a811d0ace 0x2cc0b08250983f 0x219466d81830126) (w 0x53460f81b1106a 0x222c25788a10296 0x3d1a0a5c8750956 0x305c277814b10e2)))) (q (q (q (w 0x2284255888b0aa6 0x52e43a893b095e 0x147a60bc9f3115d 0x28640b080ad07ae) (w 0x12646218183010a 0x6a40d8883500d6 0x1bb42778755182e 0x22844458553023a)) (q (w 0x2ba415c87e4982f 0x129402880850d32 0x6941c787a51216 0x21a403580930782) (w 0x6c441a851d1386 0x1b7c35c811d0352 0x214c4b781a480a3 0x2a215cc8690126))) (q (q (w 0x3ad41a481a50122 0xa9c212885300ca 0x24417c8caa8123 0x22bc08e82b9106a) (w 0x305c43f86af00a2 0x228425585530296 0x6d443a893b095e 0x21945fe88fc80a3)) (q (w 0x1a4c17840919ee6 0x2614429414b8cfe 0x55c011800e8573 0x1724003402397ee) (w 0x14bc1f78ae085f3 0x22dc044800687df 0x1be03788528113 0x12c4005811711b9)))))))) (q (q (q (q (q (q (q (w 0x21a649e88788d5f 0x214a457c0f911b1 0x8b442945e18bc2 0xc261848b62845b) (w 0x22de36f86b913d1 0x315a46cc3f713bd 0x6447648dd869a 0x23b63ea818c8033)) (q (w 0x1c41e083d50061 0x20aa018c1dd13ba 0x7764168835014e 0x24ee41181af105d) (w 0x25be0d581b11089 0x14421f7c37d07dd 0x17c48d45118e92 0x179c74f498590ea))) (q (q (w 0xd0c42f81af13c6 0x10942ac863b0d52 0x277643e85c7000e 0x3b3c1fb82970ca9) (w 0x1edc06385350652 0x10940d78565181a 0x19562e380df000e 0x19c402b805d1aa5)) (q (w 0x19c62e38467160e 0x139c27684ef0ca9 0x3bd401f835e8cab 0x36cc4298067142e) (w 0xe2c1b4836d0116 0x21e43cb87a10f9a 0x18443058d090fae 0x1c2128b670c9a)))) (q (q (q (w 0x22e27384ed0b8e 0x7640f180cf0bc9 0x1a3c1b4861b0b1a 0x33e354870f0d22) (w 0x18ec06785e70115 0x21f42e3800710ea 0x2f0c5a4408b89ca 0x19c402b805d0256)) (q (w 0x277439a808b160e 0x139c5db86550686 0x2bf427284ef09da 0x21d42ac81250986) (w 0x21cc43e85c7000e 0x95c352885e8117 0x2c0c055823f080a 0x5b4257816f02be))) (q (q (w 0x2dc45f88925034a 0x3054007806b0126 0x46c12f81c10606 0x6940b68b02819f) (w 0x1240c5806b124a 0x12746ee800f1c5e 0x70434e84b104c6 0x3cfa0ecc25f0236)) (q (w 0x2a5c1e08281071e 0x3c04c808700d6 0x3dc5b08715031a 0x97c0ec80cf0686) (w 0x33e08d89c30382 0x272c4c4806b1605 0x7040cc8189030a 0x186c3874189810e))))) (q (q (q (q (w 0x1c343a9869d031b 0x2407b8149137a 0xf6421c80930156 0x21c0e080ad07aa) (w 0x12c418140ad80d6 0x6445b88d350686 0x6740af8f0b015a 0x70403580930156)) (q (w 0x21c2a085530236 0x270c2a883c10312 0xd0c0b98302815b 0x377448280710962) (w 0x3d4408d81c1182a 0x2b44c48715030a 0x15441e080870382 0x5b458540ad9386))) (q (q (w 0x24940d28b2902be 0x3e448d80ad019e 0x24c03581190382 0x35dc0438d668293) (w 0x2b40678ac702e6 0x1c5403581c11386 0x12dc43e41898292 0x34d40c4891b130a)) (q (w 0x11da0a4c06b0292 0x21f425b80f111de 0x246c4c286a701f2 0x5cc38a41898292) (w 0x3c03b80f500fe 0x624056825f019e 0x2574056c1c10292 0x5263a18cb0819f)))) (q (q (q (w 0x230a0b9c0c10ba5 0xe942b241898e8a 0x1ae408d8acc8323 0x5e635681788333) (w 0xc6a0b3c6e902cd 0x154464a419d8e82 0x97e3298a0883b3 0x305218dc96f1275)) (q (w 0x1ae409f438f8382 0x8de3a18236827f 0x264209bc13d026d 0x1ae42b4413d8d5a) (w 0x10e625c847487b3 0x98a23ac0710d01 0x6fc2a242638d3a 0x15160058c7e88ef))) (q (q (w 0x2cf22b4ceab14e9 0x1ae44ca46538d4a 0x124e35c84928cab 0x82a10fc6ad043d) (w 0x1a8c520420b8b7e 0x1a060058b5a8ce3 0x32a061c1b70185 0x19f415e40cb838a)) (q (w 0xb2e35c82ca857b 0x281a134c26d04d1 0x184c142426d8016 0x16ce35b85b2850b) (w 0x1db2309c4ef19bd 0x7040c546e98da6 0x60e0db81828317 0x95238ac1b71431)))))) (q (q (q (q (q (w 0xe1c1fa42558e76 0xfd62f48640870f 0x2182124c2491c2d 0x38240a5464181ba) (w 0x52e349867f0d92 0x1b3417fc2ff10a5 0x178e2f188528d93 0x214a158c2b110a5)) (q (w 0x74c42942b38566 0x177e2ef885283a7 0x214a2eac5d510a5 0xadc42945d98bb2) (w 0xab61568852856f 0x214a155c2ab10a5 0x1dc429421b8436 0x1d603a885280ef))) (q (q (w 0x214a039c07310a5 0x75c429406d80da 0x7de0fb885283af 0x214a0fcc1f910a5) (w 0x75442941fb83f6 0x76e0ed885283ab 0x214a10cc21910a5 0x8a442942cf859e)) (q (w 0x89e11388528453 0x802115c22b10a5 0x81c0ff4201840e 0x79610381e483ff) (w 0x1792183c207060d 0x81c03d45e5840e 0xc06103830080f7 0x190a103c2070605)))) (q (q (q (w 0x18ec49343038c76 0xcd45428e508c87 0x1a8c60485928e77 0x164c12e81e48edb) (w 0x1b2a12ec69f1462 0x1a7c35a84b105fe 0x976497825d10a7 0x1652430c28103fd)) (q (w 0x2cd404f48ef8d56 0xfb40608de2813f 0x2b9a482c5630ace 0x249603f82b7038a) (w 0x11a493c2c1008d 0x1cc05a493b9c82 0x1f9205ac0810562 0x40456d496f8d5a))) (q (q (w 0x9b24c4c6930cfe 0x23f24c8c3530c5e 0x40417b89590f4a 0x156c3118930932b) (w 0x188e36984f10a56 0x26f615982ad047d 0x6943488d051519 0x46c35c85531e9e)) (q (w 0x150444149dd836a 0x27a62288b1e93bf 0x2daa503c7cb11bd 0xaac5dd4a098c1a) (w 0x96c01381e49433 0x11f2013c59507ce 0x17d4013425b92ce 0x373c4774027886a))))) (q (q (q (q (w 0x15402f825e87cf 0xf4416c40558902 0x97e19682bf1cd6 0xf021e8c78f0f46) (w 0x34c57b447d89fe 0x23be1978e9089ff 0x17fc4bc81d51a51 0xf409745ff8d4a)) (q (w 0x58c06840398072 0x58e2f0885281a3 0x46c2a2840d0e59 0x136a429c6b10aa6) (w 0x1a8400583d9190a 0x153c26d4a4188a2 0x23da26dc4510d42 0x136c6488d690b36))) (q (q (w 0x1a8400583d90d62 0xf664508a4108a2 0x27fa26dc3770d85 0x153e2ea858303b6) (w 0xdd64e3837106e9 0x166e24e8d050349 0x22864b18b5f1551 0x1b3238ec0fb0e39)) (q (w 0x260411e80ff0b12 0x3ec0eb82ec847b 0x162660482f283af 0x241c5f483010bc5) (w 0x250c163858891ef 0x81411645898d5a 0x178436342058462 0x57c7b4800e938f)))) (q (q (q (w 0x57e0d081a502ba 0xb20d0c3c50fbd 0xb62c185d10866 0x1912520c32d14bd) (w 0x2e6252fc29b10ba 0x3543fe4a85869a 0x14a41824005800a 0x95653c8254860b)) (q (w 0x10c11f81d30461 0x233c335404383ee 0x7e4572466b8c4e 0x2d9453448cf8bb2) (w 0x1a3c4de858d193a 0x17cc4958c550632 0x79218cc5df0d4a 0x17cc1ce4a69805e))) (q (q (w 0x524410895a94f3 0xb8a0a4c4af0caa 0x30242c842e3885e 0xb4467448218bbe) (w 0x3472546c6b90a7e 0x17d44104a978cfa 0x17444004aa99b1a 0x2d1c4fa82789003)) (q (w 0x320423e49f58c42 0x36f223ec8c908f2 0x10c11448c991b6 0x8a647188128087) (w 0xf02409c50b0781 0x129c2708973155e 0x11344948c2291b7 0x3baa471c8bb0cf2))))))) (q (q (q (q (q (q (w 0x17dc284492992e6 0x1f4055450983aa 0x18d4487828f0166 0xac4132407d8c12) (w 0x1c1438081d5010a 0x20a44ee80ad1216 0x22fc43b887b0856 0x1af43aa86a50dbe)) (q (w 0x18040ea858e84cb 0x1d400746358d4a 0x2612382c06f0e03 0x99635e875504ca) (w 0x20fa487cc091219 0x1af443b887b0116 0x28563b28a148117 0x1f2132c2650115))) (q (q (w 0xd2475a882900ee 0x109458d88b7036a 0x21dc132887b10f2 0x2edc5ce48b7930a) (w 0x22dc4398ac790fe 0x46c6214acd90ee 0x6a46048b531206 0x21ec5db84250ace)) (q (w 0x22dc4a182650e26 0x21d2132c877159a 0x99445bc873000e 0x2b42132c08b117e) (w 0x2772566c0d908c2 0x30241134ad18692 0x2b6e158890a844f 0x3af230dc61b0e59)))) (q (q (q (w 0xd241ac87310da2 0x32a45e6849a95c3 0x1ae439887330d22 0xadc03b82308937) (w 0x2b9641485df1812 0x2b9e59c895d19f5 0x13bc4824ae9930a 0x2ba443f89058662)) (q (w 0x2c0e3c4898495ef 0x2934572c94315c9 0x2bdc581887f09de 0x33c4144af784ca) (w 0x26140d88b39019f 0x73c3c888089607 0x2c0c5638ae49013 0x2b961328af70362))) (q (q (w 0xf0257bccdb0781 0x2082046c411011a 0x992208c5e706d2 0x2b1e5638ae995d2) (w 0x14d45c084111c85 0x158c1f68ceb000e 0x104638984ef0ace 0x1044581c1af107d)) (q (w 0x193c598441190fe 0x2aec34784931216 0x177c2a9876d1042 0xc9c06981768c9f) (w 0xda46bf8d2d08d2 0x2b1c208417789de 0x2f4c572826515d2 0x10462648ee484cb))))) (q (q (q (q (w 0xab402187010461 0x177c07b89031466 0x30244a186a301d6 0x21dc13288728993) (w 0xe561ca887e84cb 0x2086132855917ce 0x13940ed8d3908e9 0xf046498431001e)) (q (w 0x10c60e184af13da 0x20a41538ad11c6d 0x14fc198843110f6 0x22fc45b8cbd0caa) (w 0x15e2153c82104ca 0x1dcc3f085150806 0x992201c53f0e7a 0x14540654431872a))) (q (q (w 0x21fc59d81dd0e7a 0x1af421884bf1086 0x32e1538265014e 0x1ecc4078bf31535) (w 0x19dc0e7878d0f2e 0xb6416f84f3049a 0x37c5278f2d0dde 0xcc477989b3107e)) (q (w 0xa5c30a864a83bb 0x1e343d987630832 0x3cb416f824d039e 0x211c46580df001a) (w 0x7741988ef3114e 0xa9c06583311366 0x156446940cb917e 0x776065826510fe)))) (q (q (q (w 0x70c6fa870102ad 0x32f44a184af01ee 0xa9e13280cb0a7e 0x2cc04380970781) (w 0x12fe6e6809798d6 0x6943488d051b79 0x185635c853f1e9e 0x2cc0428095047d)) (q (w 0x4fc114856f18d6 0x1ae403684bf077e 0x60c0398194812b 0x1cd429f8121001e) (w 0x185456d8094832b 0x3340e28121146e 0x2b4a114c53f0faa 0x10dc09187150ad6))) (q (q (w 0x242c1a981970562 0x7140c181950c2a 0x336114853f019a 0x6e4114c1210c29) (w 0x65430a43bf8faa 0x336066883e832b 0x3c2818dcd0169 0x1bc4231443791da)) (q (w 0x192c32386750736 0x2de43078ebb1bca 0xcac199835906ae 0x6e41df819486af) (w 0xefe0428436832b 0xd441df82b10129 0x6e439a81951216 0x21e41ab8ed11052)))))) (q (q (w 0x21ec19388bf0e26 0x994153883f019a 0x22fc45b81dd0196 0x10c443a409590e6) (w 0x1c32065c265014e 0x1d0c59c85fb1882 0x8fc18e8cba819b 0x144406686290782)) (w 0x33642d87e11672 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,18135842856281024625795076),(3,66527433515093),(5,2040039),(6,46733204037657),(9,31435023095305515644919826),(12,3099219650765100589062),(15,1315084628981489668),(16,7969822190145161576581),(17,65288783404191010264350866),(19,4949504698702553970699979477917737),(20,436895896656224281),(21,860256254814494745),(22,633899657944423627689400148113),(24,296760455085202850214973725348550941909044),(27,3837386691973973835783),(28,39034340671495),(32,999917878961578119),(33,574460400068223070638363279400),(35,10773137257317103992836),(37,18135842874295424141959174),(38,8191250689517230866567),(39,1044903839536947253),(40,5172628524015820398903995317010484),(42,9334737114967692730421),(45,238713322386694149),(47,139102516093015),(48,22541666254865),(54,79723788034088),(55,84121834545192),(57,79723788017704),(58,84121834528808),(59,84122371432488),(60,684615869347307573),(61,648593671881523241),(62,326710787595983853626409625164066079957072),(68,9372063008604333727829),(69,1080987070099554425),(70,9408807863674694008982),(71,108313439240333),(72,77077913267912831046582324),(74,9408920467960505507880),(75,65894131807253458274287751),(78,62871780364736985262334088),(79,314473646348316744244521140240),(80,27203708975707365537128454),(81,1148538315932745878),(82,1153058409375523029),(83,123703179010133),(86,139102986117265),(87,119860593467525),(90,7674624745369370665000),(91,1144053407936053374),(93,1153060609606721710),(95,69827377356839),(96,68725852823612),(97,990909028627521670),(98,15089828494601804316697),(99,38387564173826530413551648),(100,132506655056079),(101,77077507457537815125598248),(102,9408979020803848462524),(103,139102046593040),(104,945858736152543379),(113,563017027187785773),(117,9002839860471919697972),(118,117108257235078),(119,9408839364679943987252),(120,1098999269854716051),(121,117107988783156),(123,10268876852),(125,84122639835188),(127,117108257234996),(128,10000310324),(130,8117526754821082808372),(131,1044952223887433780),(132,224858516987950),(136,1819524076835577909),(145,7674638263316085088398),(154,309514329740850451647054479385),(155,7859002109165579575348),(157,240187571662380874023208951830),(158,990910679573217332),(159,9445881515601102069975),(161,79166984888340),(162,309519165554809368008336810004),(163,4169459613796068098093),(164,77077913367027762010448025),(165,1130504673217904692),(175,8191210147224979947652),(177,136903627317288),(179,120960977658043),(180,53332018831392),(181,53332153114644),(185,563003285842657312),(186,549712177088217122676359151752),(187,623989487468036862131703652437),(188,959370085729984564),(190,8892267487368991350926),(193,9408839361381476212788),(195,463918594938707993),(196,1139547611097374772),(197,7969682573058819375249),(198,76473561164703737054724260),(199,73753035303651215169241236),(200,436900845532217353),(204,1148536116573946009),(206,1148554810285105371),(208,33853465129440271045009424),(209,309519165997400627436425879556),(211,563000534983155732),(214,53327991848977),(217,140204444491989),(233,95118829191208),(234,11611185192),(235,6936804518167793008680),(236,118761685901447),(237,11074052136),(239,11611185204),(240,1121517267924459716),(241,11074052148),(242,774709854475821097),(244,57180846399558),(249,4686036006255144190012),(250,8560027902667896725529),(251,96218475716648),(252,127005338427432),(253,127004801294376),(254,7969822186296535294004),(255,95668719894569),(256,126455515504681),(257,62128917020689),(258,70126183868674899044253736),(259,136351857418281),(260,8560307183578080985197),(261,508963388110790697),(262,6510329873),(267,11953958580309893677126),(268,101716034101288),(269,101716705206312),(270,508933148923707417),(271,8744716073670656098356),(272,1148544913069760644),(273,139102651007180),(274,265741517757497350),(275,6789194543928124538920),(276,631421964071236519981839810695),(277,8560081975006121230376),(278,8560118003803140194344),(279,1107952036370259985),(280,8560118009300698333224),(283,9408924968811891384480),(285,8523395679932774555780),(286,77380440032882045167542324),(292,4021795574921199829041),(293,1098998720098902164),(295,4686036006254808907861),(296,1085487370991141009),(297,936832844864520327),(298,77078356160951922244518077),(301,604181237950540160848691888180),(302,75264192578192593797718148),(303,10773461521438949605416),(304,307038449625372706996845379616),(305,1148557009912316124),(306,9408875428665696919592),(308,572014334193311791),(310,77077876509571710413684926),(314,468430990793498671),(315,468430990323638319),(316,77078282337941882249027756),(317,563012079385419817),(318,6494042131851214160008),(319,38387933104204405648506956),(321,69825095983126),(322,38388006967750691788636218),(323,1040455223477985427),(324,76171181631376703397109785),(325,77379554490089513793355921),(333,563012081197359145),(334,32988368936977),(338,4990062091780815244786372289306632),(341,97318524297256),(342,132503030849576),(343,17114554581),(344,97318390079528),(345,132503030833192),(347,132503030603816),(348,1121531561642491944),(349,468412845562855429),(350,77380661398322226495422679),(353,9335137992517053178016),(354,12550823988),(355,12013690932),(356,127008694264021),(357,77380661398322226696749271),(358,614083547383455043128749334581),(359,136901613223976),(360,9408852906269715611783),(366,2292179711696996158189207577559084),(368,103916265431092),(369,77380144799411771631329433),(370,1099002018633785491),(371,103916265316404),(372,103916265185332),(373,101715899752500),(374,846777896022474804),(375,9002857885867223318580),(376,9002857885867223187508),(377,9002839868169239298100),(378,1108007568621101203),(379,101166680678452),(380,544997683157966889),(381,9335174032859749687512),(382,136904298946775),(383,136901614051368),(384,101715026550825),(385,9150684000998402629649),(386,4685936918815997894663),(387,136351858229289),(388,69826370838587),(391,1819488887564034066),(393,77078245480472634096861318),(394,77380144848956864352264368),(395,1121528813467639992),(396,77380587593328784234414120),(397,123155504037921),(399,563017031214342189),(400,1121523864994226360),(401,9076897086833086128283),(402,135802438254779),(411,4575067281746565644332),(412,12685107252),(413,139100906020916),(414,47830903496711),(415,12684992564),(416,139100905906228),(417,16980090932),(419,802222928558244485494326558790),(423,257520848127757985293758201926),(426,9371945884229978734734),(431,88255421988844984502124548),(442,136904164696277),(449,1139543211977121980),(451,572025879065714767),(452,4058752127208035393543),(453,98531291680774055686422596),(455,828746454143213701),(458,140202833797244),(459,1121517267924459717),(462,72846562344937013605204020),(464,51682885181459),(469,136905372737751),(475,9076811516241478590662),(476,224306412503116),(477,9002984003701568602245),(478,508963939007643716),(483,42540468488705584999568901700238418012),(488,14499703821029274386472),(492,77077286114673363073826912),(493,7933059319581545537686),(494,18777455063629804338421861942492241973),(496,9408771827179080302737),(498,572025878998401077),(499,8707854111820072910996),(501,468430991934496847),(503,4949452701289053853514785641652303),(506,97927603583770077453402161),(508,29138736037893),(509,224854020571180),(510,69826572378191),(512,567514580172357676),(513,77078356133924276428005536),(514,132503634845841),(516,1130524467044843668),(518,1076479072627450006),(520,53882311630898),(525,15053106176229332672544),(528,53330340814865),(529,563003284902903825),(533,76473782561602588541460497),(540,9408961009154117541940),(542,572025878662987793),(544,131956429430928),(545,1071984270166769830),(553,117112150016204),(557,118211795861637),(558,544961945942671367),(566,4612113910974959231008),(567,68726724927524),(568,123709488275508),(569,14295408692),(570,882795697186939013),(571,1153045214430617745),(573,73752518749803148616515732),(574,604182749218571719067552497716),(575,9261364524272049627284),(577,1139547611097399511),(578,1842001386330562566),(582,67625804152854),(583,53332153065494),(584,553977392339886100),(585,1153061708514386092),(586,1099010815733375172),(587,9445746397715198877729),(588,77380661375799826956157078),(589,77380661330763833635692734),(590,999917878962077846),(592,1085494518420775118),(593,1148557009912430812),(605,76171182140351089174904980),(612,132501419229224),(613,53332153065504),(614,52232909922324),(615,118761551667348),(619,8523382169133892935827),(620,68725651185684),(621,968391028141760564),(622,42207532655818064186526375102639046791),(623,14905230449475850674213),(624,9445746394417134674080),(625,563012082338471996),(635,1567320846489067604),(638,7969682573058819367045),(639,1013428127954141205),(640,9335065932714930765830),(642,8302025744948517314766),(643,986405429000274068),(644,1085494518084902952),(645,77380144799408472895103136),(651,3099161102320341663748),(654,1148557009576632508),(665,36876001039406278252265522),(666,4649007398023202455628),(668,1148550411231912081),(669,137454054760658),(674,77380661420850671200747726),(677,1148550412171428044),(679,127007888285736),(683,628941247698974383220416757902),(692,67076048461901),(697,77379554490089513994887321),(704,26106183779),(706,1139547610023633084),(707,7969822190145161560196),(708,7859002107516982558760),(712,129757942939812),(715,1013428127484280985),(717,69521425955105634350530710),(723,20937612838342158098752097202355773458),(724,68010194893611054185111712),(725,15052980062794711400480),(728,140204444623032),(729,77077581330138584218648710),(730,563012082338611285),(733,4686017992406793510960),(743,27203708975711215706963988),(745,563003286044237856),(746,15638257704),(747,563017029201076269),(748,132506789404712),(749,1787985682753593353),(751,16175145000),(752,16712015912),(753,136905372803112),(754,1117024664621465641),(758,414377898989232148),(760,4575283464424686731308),(767,76473118397809972355645480),(769,1148554810352066750),(770,468400752277372953),(777,37783064352511172675223568),(781,633902378211985204091924545700),(783,508967238280994857),(785,21104030014091880470053096371689832492),(792,38387859393793699971702821),(793,508960088904769543),(794,1139538264241578024),(795,68723033874464),(796,5152328798668263857952305454391436),(800,382835107062423557),(801,544997682687844369),(804,34156139369251540314693640),(807,9408924963312721362984),(808,4685909891720541315093),(809,1139543212379840724),(810,9408875429215923265689),(811,1008875041712414745),(812,73753182904654534634020889),(813,9113736524086650372148),(816,68010194893606654997430422),(817,9445818456959310561487),(820,4612235519711314026504),(821,633902378027490730761478856880),(824,8560172056894273388596),(832,77078319285472674971369662),(834,9335178530961013309619),(849,2007092),(852,16980549684),(854,16443416628),(855,136903627317395),(857,12685000756),(863,37782363340203724858834988),(865,968391031027605556),(866,9445872477611964604468),(868,9445854489604351270952),(870,1153058409375531192),(871,3542202753600629358668),(878,468425493705162760),(881,8117526774614708133940),(884,69827377463343),(885,1639371844329447468),(887,563017579627978772),(894,140204444623064),(895,9482766002593492795444),(898,84122438541352),(899,9445881522749001597164),(901,139100905914420),(904,382838957635182617),(906,9408830365177337749556),(910,828760198239789108),(912,1022420481855488052),(913,270245117720600596),(914,1022418281489924148),(915,1139529467276443700),(917,537325220982746178492625362996),(919,140204713124030),(921,1153061708313116862),(922,14429610036),(925,38388006927186405009727496),(939,213856219611140),(940,2576173062949496708950326680076364),(941,1769943792292634630),(942,108099036648620036),(943,218254266122244),(944,846777894948618292),(945,213858904293420),(946,222652312633348),(947,3318039),(948,224851335888900),(949,7748326147773932134452),(950,1044959371517657128),(951,3350793),(952,66498890031595289398247476),(953,77078356133924276428005582),(954,3350805),(955,9445872500154771898583),(956,9039940546092263465166),(957,4990022472863264538348699038982152),(958,1153060608666992819),(959,3350807),(960,990910679572750469),(961,3219739),(963,391835709717291015),(964,1148557009375387700),(965,29017724939481407440912404),(967,3219749),(968,3252517),(969,1153061708514443439),(971,3350821),(972,42374213577169033840686215347518963760),(974,3252519),(976,3350823),(977,216057927548972),(978,1148555360443424943),(979,217707194990636),(980,1769946542883889170),(981,222105241501740),(982,990910129816936500),(983,9445872500154771120212),(985,213861052039244),(986,990910129817288756),(987,3173110225794890932244),(988,8191322747111268819079),(989,1639371844329504829),(990,1112492474402766900),(991,83568588398613),(992,626467785767267332048431906980),(993,1139542110049198132),(995,3252549),(996,3318085),(998,3252551),(999,3318087),(1000,14647129172425581174790),(1001,222657145061452),(1002,10000318516),(1003,217709342736460),(1004,27381252195),(1005,26374619235),(1006,69827377619015),(1007,33853465129440271045066768),(1008,1148557009174143191),(1009,3318097),(1010,9002857882567748780084),(1011,9445746396616225120416),(1013,3318109),(1016,192965498683396),(1017,3318111),(1018,1153060609405583580),(1020,7969961814928219381896),(1021,1153060607929024727),(1022,18135842856281024290144260),(1023,18135842856281025699545094),(1024,9445818464106874413261),(1025,8302025742199402209332),(1027,9445881522747256512685),(1028,1643838055930699780),(1029,3285357),(1033,633898146196763218805744320672),(1034,1076422440328634416),(1037,1787976885586771972),(1038,1787980734951243780),(1039,562979093835259945),(1042,508963388580823108),(1043,508929299424804871),(1048,9408884439714182652111),(1049,1139548160517644462),(1053,68722496970784),(1054,563003282755493913),(1064,84122438606985),(1065,633902378359608698476122792089),(1066,2431072543740796124378408675524400375979802649),(1067,572019281996005463),(1068,38388006886672702141603886),(1069,1148557008301646014),(1070,38085258954455229361668140),(1071,626472622282310627746025013436),(1072,105014568730665),(1073,140203907670151),(1074,1148550408010080308),(1075,131951059804241),(1076,1035897740867674199),(1077,508933148923568133),(1078,4575211414528975290444),(1079,9297843628468399939605),(1080,828746454008995975),(1099,1121515609998917656),(1104,534855082268683806469490794558),(1108,572025878663045173),(1111,1099002018432221337),(1114,139104395993140),(1115,117661972242536),(1117,56631157776466),(1118,463924093772251215),(1119,131956831363177),(1120,1139548160517644476),(1121,140754468642868),(1122,69827377741886),(1123,1677885457),(1124,633902377916778744420364763286),(1125,68727060734029),(1126,69825297276990),(1127,9076883578784056729640),(1128,56631157776406),(1130,1071984270166614182),(1131,572024230469492798),(1132,33854018585813373099032620),(1133,9445818456958974992544),(1134,69827176570927),(1135,11953958580309222031364),(1136,123710025089228),(1137,255044061059634071796221026329),(1138,51682885394454),(1139,14295408774),(1140,62126433706001),(1141,1139547610023633044),(1142,8117414157132474925108),(1143,62126568153133),(1144,8264825944947502260245),(1145,9408852906269715611798),(1146,140202162692249),(1147,76473745654660274538610741),(1148,15053106167432971141196),(1149,10268893316),(1150,140199410892852),(1151,27808430148951556166459412),(1152,8302007711854148894856),(1153,828757999954894900),(1154,563003285439946784),(1155,9335174030110970544343),(1156,9445854497302006997205),(1157,17114325164),(1158,1139511871801598004),(1159,1139511871062573096),(1160,1148538314254655638),(1161,1108009217821393049),(1162,139102516609076),(1163,1139538264241578036),(1164,999917878962077875),(1165,16980295892),(1166,2875675),(1167,68727664902197),(1168,855768051907453070),(1169,139100570148916),(1170,8892344033167883149352),(1171,10773137251818203668484),(1172,77379554494590914934702240),(1173,1153060609002799292),(1174,77078245480474834059698351),(1175,1121523864993734708),(1176,3320765255823988736044),(1177,9445854496202025525432),(1178,7231862344207974834228),(1179,1085495068713132084),(1180,1139508573870653492),(1181,143617064669095602870617800708),(1182,572019281996030039),(1183,14832804046),(1184,222105442885678),(1185,101715093651496),(1186,1841985443277717510),(1187,105015844151461),(1188,554003234286264407),(1189,80274080735272),(1190,76171182140351087295758389),(1191,9371945885879246176398),(1192,9297843613625530097688),(1193,1013430326977044532),(1194,123709488152729),(1195,7859236316688711581841),(1196,1130504672546816052),(1197,1085491219885859022),(1198,16980353230),(1199,382843355748802580),(1200,9408961008054606430392),(1201,572019281996005438),(1202,1139528917520515124),(1203,950360687451996212),(1204,79172420993056),(1205,140752589643984),(1206,1139547611097366580),(1207,7859159749997756579892),(1208,74357940935341591244529842),(1209,9445746396066469290144),(1210,8523409190178209865781),(1211,70125704383946569150660660),(1212,1139538264241840292),(1213,69827377725500),(1214,1099005867595538637),(1215,132506654711860),(1216,136901614051380),(1217,136901613223960),(1218,16980295801),(1219,84122639843460),(1220,138000320208948),(1221,69827377725493),(1222,5111771407403501696471286104228000),(1223,604171565252566992884712636468),(1224,9408920468511067455663),(1225,116556286443604),(1226,77078097730863163929305140),(1227,9445818460806594298020),(1228,33854018585810625662386222),(1229,572010484829143110),(1230,4612240023311276949550),(1231,108308875313222),(1232,136904298930200),(1233,77380661434359821083853020),(1234,83572547723273),(1235,69825901322327),(1236,5132068673496107380244853863981089),(1237,3320792278522472734724),(1238,76171329727821077353693380),(1239,38388006891177951707627582),(1240,572025879132758024),(1242,1067415241073754160),(1243,130304812490874),(1244,572010485164728352),(1245,178676679950412),(1246,132503634845736),(1247,1148553160883421371),(1248,1044942874078519316),(1249,16980336855),(1250,9445872510601608790190),(1251,9445854497302811967528),(1252,9335047914476721348704),(1253,16980091054),(1254,140202699579596),(1255,130300517498972),(1256,1153058410315260088),(1257,1139548159443697837),(1258,959349193935314996),(1259,69827377856604),(1260,62128917299292),(1261,4686036006805437251688),(1262,9408920467960707399833),(1263,1013432525932642388),(1264,77380661308242536896782496),(1265,62128917299232),(1266,62126433837088),(1267,139104396042404),(1268,9003024538847128756420),(1269,53332622934041),(1271,1153058410315186392),(1272,16107118697),(1273,62128917282848),(1274,633902378396466153429483135184),(1275,633898146676441616215547707565),(1276,51133398310982),(1277,4169432591650964299855),(1278,4058752127208035762198),(1279,1044959372659425413),(1280,53330475188249),(1281,563003283896442905),(1282,140204578291884),(1283,15053011584692426702852),(1284,508966138500931663),(1285,218254735982601),(1286,617055278336622609),(1287,68723033899040),(1288,38388006891177951573426236),(1289,77078097897519442973646900),(1290,34154442039086787814539268),(1291,508960088904769561),(1292,7674633752568625463336),(1293,38387896282777701094899756),(1294,1139532216055480524),(1295,68727664943149),(1296,68727664648261),(1297,7674638264415596716168),(1298,62128917299225),(1299,572019281593294873),(1300,140204713058492),(1301,238708374114467845),(1302,83015275585544),(1303,114905944981512),(1304,1121526065158439108),(1305,1098981124422664244),(1306,9372080965826292457557),(1308,53327991832584),(1309,73753035303646265017598037),(1310,4132561614353581309996),(1311,8191286718313780134033),(1312,68723436593172),(1313,544979540074897433),(1314,9408771817283475685518),(1315,9003056067342853505173),(1316,572019281996038231),(1317,1139547610023633080),(1318,6510313489),(1319,563000536660877337),(1320,75566940623001156505264275),(1321,563003285439946777),(1322,27808430162463454560198676),(1323,9408839394920943370390),(1324,140754468741294),(1325,68725651431484),(1326,563000536661000252),(1327,171523084407766836593014130278595991814185),(1328,1121520017173307605),(1329,563003286044188704),(1330,50583239565331),(1331,1148554809278431448),(1332,887303695665373225),(1333,382835107532316680),(1334,1148536666665304217),(1335,62126567981073),(1336,1153054010859307213),(1337,16118796218247631296296920847959080966),(1338,8322211925),(1339,1148557009711145185),(1340,76473450493252542641373236),(1341,140202833830103),(1342,110621398517234025747955790),(1343,572010484829044758),(1344,1112490274037334068),(1345,123709353918617),(1346,69827377815599),(1347,7674638252319962153096),(1348,1148541614467752086),(1349,8523409190731657134287),(1350,77077507516135194125549774),(1351,139102651064473),(1352,972878684850667668),(1353,563003285440167968),(1354,9076811516241478590614),(1355,1153061708783010014),(1356,13429792697192867651637),(1357,13429792702691700809772),(1358,508960088233680921),(1359,572025878662783001),(1360,990887036851585172),(1361,38387490413869084560539692),(1362,468430992404308006),(1363,68725651234869),(1364,72845824371577529225871400),(1365,69827377872990),(1366,9445746394417134698656),(1367,77380144799408473029337248),(1368,563009333559468085),(1369,972894630654484501),(1370,4685981958661636628521),(1371,959350843001315380),(1372,508963937061052424),(1373,1085495066699866164),(1374,1148538315999994006),(1375,1148548762098712766),(1376,8855473099851636269140),(1377,8214690355266556165292223898001429),(1378,9076798001594171441305),(1380,1153060608667197628),(1381,572025879736934494),(1382,123616502397244664659222549),(1383,1148550411231813822),(1384,9408920467960707096639),(1386,1085494518219325606),(1387,468418346275381265),(1388,56630687973398),(1390,495453140528324646),(1391,2576175538828874190838386907365422),(1392,5192928282311991996142401607950369),(1393,140754468700334),(1395,140204713058519),(1397,1139547611097366712),(1398,1139534415213011092),(1399,1121520016569286852),(1400,9002857882568352759860),(1401,69827377872958),(1402,77380661402831873436532908),(1403,72845824340035836140724360),(1404,9445881516150925017260),(1405,77077913263409231419187252),(1406,62128917282841),(1407,9445881518899099713708),(1408,6493974569610130817105),(1409,10201341985),(1410,3136320334185749331972),(1411,508963939007627272),(1412,1819524076029780000),(1414,4685972947612547407904),(1415,972894631594459229),(1416,3837314625581896466439),(1417,387322213545590788),(1418,307042076292124062643646701588),(1419,572010485097603104),(1420,1148557009375387838),(1421,1153061709319692478),(1422,2619698892536864374823),(1424,3099287204209620992004),(1425,3959857172),(1426,309510702373046261654355296300),(1427,57177356402705),(1429,508960089911697440),(1430,22542136057878),(1431,76774611649632621593542664),(1432,9408965508355497582782),(1433,1040453574210543748),(1434,69827176046639),(1435,69825296998447),(1436,1148557009375387855),(1437,46732801155089),(1439,8389361723),(1440,468430992672219143),(1441,382828510462550021),(1442,468430992672809039),(1445,8523595835),(1446,990910129816895621),(1447,572024229395554336),(1448,69827377455136),(1449,14967038078),(1450,468427693399597064),(1451,22542136057876),(1452,468427692124020744),(1454,1044903838731378713),(1456,8117414157132810461236),(1459,544997684701659233),(1460,66800826171964430826479758),(1462,68725181653069),(1463,468427692258435089),(1465,4685981958661636489263),(1466,563009333156831302),(1467,69822209974304),(1468,567488191557648428),(1469,4686036006805034557527),(1470,4161118240),(1471,38386863166017186210103340),(1472,68725584339012),(1473,9335151509363249086651),(1474,7231862348606625349765),(1475,105011884048467),(1476,508960090381574231),(1477,1121528813534683332),(1478,4686036006805034360880),(1479,633902378211985201893505482950),(1480,314470623923253898957675675692),(1481,1824027674583752780),(1482,1783495277937418316),(1483,311990209856341742286021501006),(1485,123709488275664),(1487,56631157776435),(1488,563017579560869933),(1489,572025878663061551),(1490,138544975421525),(1491,68725986926624),(1492,2271887396154698909608893827563536),(1493,76776124715054913644306484),(1494,76776124715054913040326708),(1495,131956831232041),(1496,562996687296487477),(1497,42540468488705584999568908849211900029),(1498,633902378211998715990989471889),(1499,138552692973661),(1500,1148557009375371469),(1502,8892267488468502978700),(1503,9445881521099734130863),(1504,139654889046108),(1505,468427692862636064),(1506,123709420413013),(1507,563012079989465129),(1508,1148550411634524366),(1509,123709421158521),(1511,9445854496201354182809),(1512,626472924403049032666014458040),(1513,15436030057),(1514,136903896260761),(1515,1004422578101199045),(1516,4685909891720541315092),(1517,9335065929974743072916),(1518,4990042280206309504203040901742740),(1519,8560172045896539406396),(1520,8892375598502147031173),(1521,1148554809278136473),(1522,70126220951342823417462991),(1523,117661972242528),(1525,1099002564899086405),(1526,13429720619805472890917),(1527,689131017068421254),(1529,62129319985231),(1530,62129655578641),(1532,7969961814928219381908),(1533,563000534983155748),(1535,21442624430087),(1536,387348602160300036),(1537,4990022472863264538348699643019289),(1538,508967237542346793),(1539,29139474259987),(1540,11073388584),(1541,84122639941766),(1542,29140078297108),(1543,572013784035156053),(1544,468427692258304017),(1545,7315234848),(1548,9076770979996407218326),(1549,311990209745647764845791658016),(1550,567488191557632039),(1552,1842020078028251140),(1555,10847153946333620658216),(1556,2515298598551167526545801852846121),(1557,544961945942655001),(1559,508963937195335697),(1560,563003285842878496),(1561,563012082338471968),(1564,77380661420850669992739022),(1565,1121518367771648213),(1566,53327991848980),(1567,72845824331028636885983372),(1568,139103322218702),(1569,9445881505701805949078),(1570,990910679573217428),(1571,8302034751048126169233),(1574,77380661434359821083926753),(1575,4575220423377497456711),(1576,9445881521099398504670),(1577,4612235519711314026529),(1578,1153060609606951132),(1579,572024230469156911),(1581,7969714099905478328452),(1582,544974042382540825),(1585,1153061708313141438),(1587,81915294171144),(1588,9335065929974743187604),(1590,140754468946125),(1591,1148550411634614491),(1592,9076811514592278274198),(1593,9076770979996205965462),(1594,77078356160951921304895701),(1596,1040455223410622617),(1597,69826572509201),(1598,1076487318427402390),(1600,9002984002601856114836),(1603,53330475032593),(1604,1153061708514320556),(1607,1013428677710028948),(1608,9076798002144061571207),(1611,1121518367436087431),(1612,9076838537839242788999),(1614,1139543212446990500),(1617,1148557008704381135),(1618,572019281996005467),(1619,9076798001593970188423),(1620,1130525566757953671),(1622,572025879736934462),(1623,9445881507354093682848),(1625,414377900196921350),(1626,8302007728900203028615),(1628,4132561606655657492524),(1630,1148541614467260563),(1631,1153061706366836926),(1632,9076838540037728886919),(1633,139102718173331),(1634,122609976647877),(1636,62129789796369),(1637,1135039063399170237),(1639,9076798003793396162695),(1641,508967238012370985),(1644,1121517267924459673),(1645,8892253978219376681096),(1646,29140346839060),(1649,122602056712224),(1650,10773344424549230477316),(1651,77380661380308926557970608),(1653,563003285440143392),(1654,1108005919353659542),(1655,9371959417022582866041),(1656,1121528813467402393),(1660,76774980832238470750716049),(1661,140204713058524),(1663,1148557009912266936),(1664,563003285440167961),(1665,633893310382759229058416877628),(1666,15436669071),(1667,9335178535360133562461),(1668,1837521980522930254),(1669,9445881522749001154671),(1670,3763397025106856566790),(1679,8191151596581063671950),(1680,4686022491057880162372),(1681,1837528577726980174),(1682,88859885128367218314510342),(1683,4612235519711314026566),(1685,1842018980395655174),(1686,563003285440069692),(1687,1099010816069132484),(1688,69826371084375),(1691,563017029805056045),(1695,972878684850651272),(1696,117661570228367),(1698,1135030266232471759),(1701,69825498677327),(1702,76171181631383852504711209),(1703,67405252188283597323616392),(1704,572025879132741702),(1706,9408961008055076266168),(1707,572025879535558743),(1708,69822142816288),(1710,17114587340),(1712,572019281995980887),(1713,1157565307067269232),(1715,119860794851527),(1717,727940178934488086356751859717),(1720,4169428084752130580505),(1724,1787946645930033170),(1725,9445746396616225054880),(1727,14228693133),(1731,8707908162163903733966),(1733,1139547611097366716),(1734,119861063303365),(1735,8302025743299115630740),(1736,9408979023553500029150),(1738,37782510954677715259981856),(1740,68727664525357),(1741,56630687506451),(1743,495453140528414807),(1744,1324083581899038729),(1745,81916367994905),(1746,118207768879236),(1748,4649011904371877331020),(1749,68722496839697),(1750,563017029335531597),(1751,1918569481602930360324),(1754,1148555359436914863),(1757,9335178535360133865660),(1759,9445818456959444689056),(1760,508963937866604583),(1761,1139534415213011140),(1762,307043285955930541509908742220),(1763,68727664771117),(1766,123709689569425),(1769,123315045791160495952724012),(1772,18135842874295424141901830),(1773,71334445664062866655125668),(1775,123314270987379752888311884),(1776,2140029502325107515398),(1777,37782510945688110338900000),(1778,468430990793367584),(1779,508967238012510256),(1781,563017030140936269),(1782,468427693399597124),(1783,257520848127785008541058302022),(1784,1067474069577007252),(1785,468418346275250181),(1787,3542193746401240399948),(1788,25692551701197325070286852),(1791,69824827506767),(1792,941314451910230057),(1795,1783478785128718412),(1797,8744770122914773704864),(1798,3320796782121629925382),(1799,572025878663061566),(1800,2576175541549842782730036271595564),(1801,140203907670182),(1802,9076870068535266394247),(1804,8523368657784918974599),(1805,8486515701484524347494),(1806,37783101318059662709833774),(1807,495453140528324659),(1808,490925348289355796),(1809,9445881521099197178046),(1810,572025875709927444),(1811,116561924366485),(1812,1787996129121157170),(1816,9445746397715535364256),(1819,68723637919792),(1820,224854221955118),(1821,53330475089945),(1823,562979093835227141),(1825,68726725238869),(1828,468400752277356569),(1832,69827377856572),(1834,495453140528382039),(1836,382843355748802585),(1838,53330340872217),(1840,62126568210473),(1841,76774980760177028422090894),(1843,563003286044237904),(1845,68723436593188),(1846,572024229798330447),(1847,572024229798355023),(1849,8302025743299115614368),(1853,468427692728123400),(1854,2271751207637107473953484406128649),(1855,8523726907),(1856,468418346275381273),(1857,3837206520499544596488),(1858,68726725271643),(1861,68726724976693),(1865,68727060545581),(1866,508967238012370989),(1868,4169459613798215843917),(1869,29319956398883712532529156),(1872,37480869840641306955325488),(1873,4612235519711716900941),(1875,108308875436111),(1876,222109872152620),(1880,572008833816616993),(1881,120960776315013),(1882,62128917037073),(1883,554003234286264358),(1886,563017030140862524),(1887,74357719596934553157288071),(1888,74357129229057799958372487),(1889,121502545084448),(1890,1139540463667921060),(1893,391835709247488007),(1895,508963938873499696),(1899,468412297619251205),(1905,123709890969806),(1908,572025877991931983),(1910,15101305038),(1911,1567320846489067599),(1912,1148550411231920273),(1913,68725584339004),(1915,50583374045252),(1918,1677901841),(1920,9408961008055076266200),(1922,69277554966580),(1926,508966138500743209),(1928,9261310487124506099878),(1929,1139547610023706840),(1934,19663732835),(1938,722988416932649641539545645060),(1939,5922721114836959459402475278508036),(1942,68726724927508),(1943,468400752277233669),(1945,141304223629408),(1946,76473450434699698895233044),(1948,1783487578738401321),(1951,7305658333200229924999),(1956,563000536124137532),(1958,140203907670214),(1959,5172633493308612027649046307143830),(1960,10402971780),(1962,1639378441399410732),(1963,1783494178157273166),(1967,468418346409451527),(1971,382835108136296470),(1977,8892267488468502978696),(1979,1139544861982810300),(1982,9408979022454055510207),(1983,4685981960860659482665),(1990,53329065615380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598879 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19540a482e31dc5 0x52629f8743095e 0x39641b485df1381 0x9940a4883f0f7e) (w 0x32e0658331012a 0x3cb20a4c8091535 0x32c5f341959c42 0x21fa065c2650ab2)) (q (w 0xf020eec6b914ee 0x10bc67342a78136 0x177c60489970782 0x376c32742e38e86) (w 0x74e0e982b30bee 0x74a18ec7430925 0x99404a831d067e 0x2ecc11b40958196))) (q (q (w 0x29ec1e0842f0c4e 0x14fc3a181b914e2 0x2545e240cb8d72 0x31044d1409584ca) (w 0x9961388de083a7 0x39aa04ac09510e5 0xc765bc86d70292 0xd465208cb91e59)) (q (w 0x108c1a880db0639 0x9ac1e887b10552 0x6bc31b8e5d06c6 0xf841e0426b8662) (w 0x2de218ec1bb1222 0x9de52082d904ee 0xb7627586f105b9 0x163c1b48697131d)))) (q (q (q (w 0x179c1abc6a30b22 0x29741b48bde877f 0x10c645f88b687a3 0x33a1dfc327077d) (w 0x21fc36f86a50856 0x27c42c18831009e 0x175443d8877107e 0x4940454437812a)) (q (w 0x22da21bc437097f 0x10de21b850393e2 0x2af434180af0b25 0x8ec0ed811b11e6) (w 0x10dc29f883f095e 0x2542c185d51062 0x17545ae83948a23 0x140c21b80950a22))) (q (q (w 0x14463298cfa886f 0x176443f804f10ed 0x144604a84370a22 0x256a03cc07910ed) (w 0x314434789f51062 0x15ae63787430a7e 0x10dc2ec8511178a 0x4543824437812a)) (q (w 0xbb208ac15302ae 0x164c52383df1996 0x175460486a30b1e 0x1a8c51d45118b06) (w 0xbca2c8c5831812 0x233c523823f058a 0x160c4bf8c090d46 0xb1417745fb8bb2))))) (q (q (q (q (w 0x284c4c8823e8c1f 0x25e41e0854908ae 0x160c60486351062 0x10dc2ea86a90d6e) (w 0x164230ac87f012a 0x10dc04a85918baa 0x13bc2c8462989de 0x18a631486148c6b)) (q (w 0x181c41782390e29 0x179c1ef84e517ea 0x163c52385910eda 0x160c2ea8c090d46) (w 0x18543768437012a 0x1856314889f0b8e 0x23f2314c6b7171d 0x1adc2c1897f119e))) (q (q (w 0x233c3478db48cab 0x10dc32a47018d6e 0x21fa30ac0950c2a 0x18d430a8655930a) (w 0x185643b8437012a 0x74e29f873d03a5 0x7ec03681211e7d 0x36d447e41fb8726)) (q (w 0x313231ac2f712b2 0x25435b873d0d52 0x37c2386c615086e 0x164427281b9148e) (w 0x163c2c983df0c0e 0x160c2ea8c090d46 0x1c3443f8437012a 0x86c2fd45918c2a)))) (q (q (q (w 0x31bc35b8e1305c6 0x185421b80950b22 0x97c1fd421b90e6 0x106c31b82970f2e) (w 0x97e19881af1cba 0x2be431489bd13ed 0x188435b8547137e 0xb8e3a18c6f0bb2)) (q (w 0x191c322828f1601 0x264155828c886f 0xa3631781f906a6 0x11722c8c3df1995) (w 0x34243e845fb83da 0x82c3068e390f4e 0xa8c60284250bf6 0x398447788790652))) (q (q (w 0x182436f87370692 0x1ae42a982a3180a 0x10c410d887710f6 0x1794027887e8c0f) (w 0x21dc303821b0d7a 0x18561c286328c0f 0x3df2314cb411625 0x1cf46c8885b0596)) (q (w 0x21fc257853f0d72 0x2b445e342cb8c0e 0x1c361a48bc68c67 0xb2e10d86330595) (w 0x9da1cac3950c0d 0xcc413d8bc70f7e 0x86c2e183950e26 0x10c443c887b0596)))))) (q (q (q (q (q (w 0x1cf44f0877284ef 0x3c0b888708597 0x26c0cc819f08b2 0x33c056838f071a) (w 0x9b41a48eb51052 0x6d408d8c050c12 0x1af410382a316a6 0x21dc10d82770e26)) (q (w 0x2f1c5a98ae082e3 0x1c4c35e8755120a 0x9dc35b887f10ee 0x21720b8c21b02e2) (w 0x3014767820f04e2 0xcb436b8ebc872b 0x21ec0b8808a865b 0x1af41038c7882e3))) (q (q (w 0x10c610d817104ee 0x1adc65186a503a5 0x5c643f817104ee 0x20fc3888c1d0c09) (w 0xcc413d8bc70e26 0x5c410d85c90546 0x26140b8c87b0862 0x1b4421287988863)) (q (w 0xcc45e386f70692 0x224427786b70546 0x21fc10d82f90b92 0x2f2c0b882770862) (w 0x1734003427782e2 0x5c413b8431912a 0x15fc48b41718436 0xc2c18680bd0cf6)))) (q (q (q (w 0x82c43583371b5e 0x139430a84251966 0x33c1f485e5015a 0xd244858e610482) (w 0x2d4c08d81bb1e9e 0x21e443b842b1052 0x49435c87130d7a 0x5c443f86a90dbe)) (q (w 0x2f610d85c90546 0xe340cc86991271 0x83c0e48a328417 0x9de0f38281047e) (w 0x147447e820b0781 0x1c2c35480f71386 0x21fc05e85531322 0x88205ec08b02e2))) (q (q (w 0x264447e82f70986 0x82e10d86bd060e 0x3a140c4ef13e5 0x147c01883d704a6) (w 0x1c544ee81971a8a 0x3dc39a80850306 0x46c62184991052 0xa0409f81a90362)) (q (w 0x2f437686bd0eaa 0xa040d7883f02e2 0x2f2018c553017a 0xf8c30d413f8502) (w 0x1c5430481c90a3e 0x109414d8de7072a 0x60c4c881610b6a 0x2cfc41480f702ee))))) (q (q (q (q (w 0x1ae438982a30362 0x6a42cc84ef0dda 0x2e045f58e4282ef 0x1af43aa817684a7) (w 0x1bb410d85c902e2 0x82c09f8031017a 0x21dc2a981710062 0x54450688288063)) (q (w 0x46c1bd80f70316 0x86c2e48955037a 0x5c401884af197a 0x1a8c19f8af0817b) (w 0x18b41c688c8827f 0x1c8452341778a7e 0xa064ca80ae8417 0xc2e3ea800f0ce2))) (q (q (w 0x95c19582dd06ad 0x48c7498e610d66 0x24c1a483531216 0x7d420a830b0452) (w 0x29ec39a88290392 0x21e4183822f1856 0x21fc41f86b902e2 0x2f435e85e50806)) (q (w 0x86c15180310b92 0x24c35988ec8247 0x2340d280870132 0x3afc007408d8a7e) (w 0x234485872905ee 0x3a046c7350d72 0x42c0908c670c6a 0xe3424e41f58e6a)))) (q (q (q (w 0x14fc046856d1dda 0x3bb414583c0811b 0x20a40fa808d02ee 0x7242c186a30606) (w 0xa8c3028c2b03ce 0x172429f86bd060e 0xc453d81710246 0x2f441f821b00ce)) (q (w 0x2f63ea8760811b 0x232091c2c512e1 0xc643d80310372 0x21d2046c11b09f9) (w 0x5c610d82f90062 0x10641d783f319a5 0x5c4218417780ce 0x74a018c21b0062))) (q (q (w 0x5c635c87e1081a 0x4fa018c03110e5 0xca420041d38d26 0x8a62918e6683eb) (w 0x60a12bc64914bd 0x3c9a0b0c54d02c2 0xccc3cb81091e5e 0x6bc72e841b028a)) (q (w 0x5162e482a31c76 0xc443a8b1910fd 0xb1653a83490517 0x2014137845d0ead) (w 0x2ac40e586eb16f2 0x296c2318bfb1762 0x13bc0d380e101b2 0x16e402740e18662))))))) (q (q (q (q (q (q (w 0x18ec38980e085bb 0x21dc162821b0062 0x20c057872a81c3 0x116400783c101f6) (w 0x66453680a30d32 0x6ec0d28d050126 0x46c5268829147e 0x20e3898b530692)) (q (w 0x1b4437985e70739 0x20fc04186210d02 0x13bc37683490062 0x3c92041c71316a6) (w 0x2de46e9826f0f2e 0x298c1998ceb07da 0x39740d78b431526 0x1c4c04184ef167e))) (q (q (w 0x38410d80310c76 0x20e10d85cd058a 0x86c051c5cd116d 0x32e2041c8770106) (w 0x1bac37c40e1879a 0x21fa0ccc4ef1a5a 0x21d4041834910b6 0x1bda0ddc083014e)) (q (w 0x2692162c367092e 0x1bcc27285731de2 0x7443cb880f0bde 0x84c0e4801505de) (w 0xcac5bc826f041e 0x1c4c16283270662 0x19fc0dd821b0c76 0x10d41e186d10d26)))) (q (q (q (w 0x1ae439886e50782 0xd2456787430a7e 0x29c43a80310106 0x173410d40158106) (w 0x1ae429f8af48377 0x541208be70e86 0xd2404185590376 0x24c5f740158062)) (q (w 0x3bc0d2831d19b6 0x2c0c414811b10ca 0xcc443b8c8716a6 0xd941b081a90516) (w 0x54018821b0e26 0x28a40184083800e 0x21fc00a8361064e 0x65c1eb817c834b))) (q (q (w 0x60c11c87150a3e 0x20a448580f702c2 0x21dc6438b0316a6 0xd941b081a90662) (w 0x1bb4018821b0e26 0x20e0418015034a 0x5f6709886310c1 0x20e003808310e9)) (q (w 0xd8419380cd10fd 0x21d404180150062 0x1b941e040cd800e 0x1ae43a18acf0e62) (w 0x251c17741838a7e 0x1a4c37383c7060e 0x1cb454b84e5095e 0x10bc3138237155e))))) (q (q (q (q (w 0x36fc0c18a7b0782 0xd941b081a9064e 0x86c01887430d7a 0x33471b853f0d72) (w 0x15645f380150106 0x5610d85cd0106 0xcb455880e11a59 0x21dc573887f0662)) (q (w 0xa6414880310c76 0x3c12041c21b002a 0x20c018863b0e26 0x159c20b8dd28107) (w 0x20140cc835d19d6 0x13bc59f876307f6 0xa4414c808310ee 0x54018863b0436))) (q (q (w 0x20e10d85cd116e 0xf0437285490d01 0x3240be839d0bea 0x77404140cd8c42) (w 0x20c05388750062 0x5414780ca814f 0x2f2c04180a70062 0x2bda00ac8730106)) (q (w 0xf02038cafb00e2 0x5f463140839002 0x31bc04140a78c42 0x238a041c6210e86) (w 0x52065c06716aa 0x35450a40e191ea 0x42c598812d0692 0xdec3228a570c12)))) (q (q (q (w 0x17402b81e9079e 0x1ae400a84510ef6 0x304c4058f548307 0x21b427d8a090fd2) (w 0x278c29084c70306 0x20fc2128afd035e 0x117c43d887710f2 0x1b7c37688bf002a)) (q (w 0x272c65380c28307 0x1b7c22886b90f4a 0x3840c141978a36 0x15fc170869a8333) (w 0x14d43e18bf3044e 0xa3c2f383cf10be 0x1af43048de70c8a 0x131c2728425117e))) (q (q (w 0x242c1a089d2834b 0x1dec02981a51662 0x2bf44f184e50a42 0x21e441f84251606) (w 0x1204389887b10ee 0x22fc07084510d72 0x66400a86a70dbe 0xabc0cb8d8c8333)) (q (w 0x2124215882312ca 0x65e00a86a70dbe 0xdec1d18a2d14ad 0x6ee0318e7c834b) (w 0x74635e81990ea9 0x14d45e183690f69 0xd6c40a873283bb 0x38441f420f8692)))))) (q (q (q (q (q (w 0x6dc03e87328437 0x21e42128a030692 0x20a443f8ba703ba 0x74424087130332) (w 0x14c57e84c709ca 0x278c290877b00c6 0x109435c801508a2 0x1f610d88bf035e)) (q (w 0x7720ccc7c9042d 0x159c2b284e5098e 0x2e9c24080150e26 0x21dc03e887a83a3) (w 0x2ce450e8c7480fb 0x6120eec6b91772 0x21c03680731ea2 0x21e15b8cdb0a32))) (q (q (w 0x541578aa90781 0x1c4c135887e830b 0x540ee88770c76 0x193a10dc21b00fa) (w 0x8aa113c00f06ee 0xaea120cc090bbe 0x4cc3bd8b21034a 0x114435c845f0262)) (q (w 0x329c113428b802a 0x114435c8735030a 0x61610d807d002a 0x1ae41db83ff1735) (w 0x1f42538451151a 0x1341cc407d802a 0x1ae464c404d9a0a 0x30a10dc01508a2)))) (q (q (q (w 0x10ac6da88291396 0x86c00a86a70dbe 0x1f400a851b10f6 0x20bc0fd80c28437) (w 0x272c41985e717ea 0x86c44f851b1b6a 0x30e00a807d0dbe 0x1f4255854f0475)) (q (w 0x1411241fb802a 0xa5c02b805d16f2 0x6bc72e86370ef6 0x21fc2128a030662) (w 0x20fc228871310f6 0x30c0fd86b9002a 0x882002c9f110ee 0x1f425380150a9e))) (q (q (w 0x159a002c015000a 0xdcc1e040c384c2 0xabc49f87b5001e 0x114435c8c990e6a) (w 0x7ee00a800500fa 0x1cc04082b10155 0x47c209800f0882 0x329c0c9819b1216)) (q (w 0x1ae41c684a50c5a 0x11440fd862d04da 0x11f2040c01500fa 0x114425382d11516) (w 0x1f400280810d5a 0x233c5024005802a 0x1f63108681157e 0x1c044df8509047d))))) (q (q (q (q (w 0x61400286210d72 0x28f47454081802a 0x177c33540ab846a 0x189c39686e7137a) (w 0x1ae42538451151a 0x17642b5411f8e86 0x540028081023e 0x3840c1887e800b)) (q (w 0x21ec1988a9c8103 0x38443b8005107e 0x1aac1dd40818102 0x8ec07ec0fd023f) (w 0x20604080150956 0x20fc21281af1805 0x60e22886b910f6 0x20400280150b9a))) (q (q (w 0x77443f408190ee 0x20600a8081030b 0x324408b80fd001d 0x114435c84ab093e) (w 0x317207ec83f002a 0x2e9c0b984171356 0x6bc02d8c03034a 0x114422f86b90662)) (q (w 0x3f400285cd002a 0x21ea040c8770102 0x1b0c1bd8369077a 0x173435c8015158a) (w 0x20443f8197000a 0x60a08bc0050b9a 0x5408b8173824a 0x245208bc0050b9a)))) (q (q (q (w 0x61408b4183860e 0xd4c0a54117802a 0x182423987330e5a 0xc1c424842519a6) (w 0x20435c801501c2 0x45c37687550b9a 0x520a5c6bd000a 0x17340a5800502e6)) (q (w 0x2bec22d414b800a 0x4847604173836e 0x6dc0488173001e 0x1ae420a84271046) (w 0x336a0c2c73508a2 0x329c25283c1008a 0x21940b9800f0242 0x6140e881a90636))) (q (q (w 0x1ae40708735055e 0x45c040801508a2 0x11600285cd0296 0x39c070c7750f95) (w 0x2e40d2800111be 0x2d5c6018b2d0516 0x114422f86b91606 0x17340338125002a)) (q (w 0x1160408045000a 0x21da040c6bd0305 0x13fc0974045808a 0x3f462e806706d2) (w 0xdec544810b000a 0x5435c8045076e 0x70466d40058aa6 0x12ac07f8c80808b)))))))) (q (q (q (q (q (q (q (w 0x31a073c6ad08a2 0x270c44688b91656 0x22c207ec00513c6 0x278a07ec0fd1386) (w 0xa7c1a5897b0c46 0xd9c1b1888f1112 0x1407e8331120a 0x270c45c40fd898a)) (q (w 0x12045cb888e822f 0x52e00284c707d2 0x159c0a584ed018d 0x31a0b9c9e3084a) (w 0x2b040c2cb67079e 0x278c2b3814b02e6 0x17542d6414b884a 0x12946e286950c12))) (q (q (w 0x109427784ed0236 0x21cc26385210d76 0x52c1c689e30ace 0x211a0a5c42507d2) (w 0x1442784250eb2 0x17540ed87c082e7 0xe34599838b06d2 0x2e543e681730b32)) (q (w 0x131c27784ed109a 0x130c4f185670a42 0x10940a58841109e 0x156400284810d7a) (w 0x9a471c414b87d2 0x3034754836306ca 0xf040a5887a82e7 0x156425f40fd81fa)))) (q (q (q (w 0x7c60340fd81fa 0x19045ca87911416 0x52e1d28df8803f 0x22020c9c565082e) (w 0x31c4f14197800a 0x3f41e181970337 0x15fc5a240fd90f6 0x1a9424a858d115a)) (q (w 0xf041b485f90bbe 0x14d44e183e91786 0x159c26384ef1172 0x6960b480050902) (w 0x306c04d84c50781 0x70415b80450166 0x105c2ad883900ee 0x12040d28415084e))) (q (q (w 0x26c11141a5800a 0x70415b80450166 0x184c41c88b900ee 0x158c20a8427082e) (w 0x223c42781a50aca 0x69607e863b000a 0xa540238673013d 0xca44a0836d06ca)) (q (w 0x30342e7838b1d52 0x2c5c1dc8acd02e6 0x1e443e6856702d2 0x18ec2408b951726) (w 0x33a04fc52b02d2 0x20a408d8f7319f2 0x20a20b9c1b510fe 0x14482817300ee))))) (q (q (q (q (w 0x27c21384150a42 0x27e0d280fd107e 0x2dfc7548b3706c9 0xe1401b41738fa6) (w 0xb5c339867714fa 0xd9c69584610486 0x158c0b9832f181a 0x105c3e988170772)) (q (w 0x27c0b48b170aca 0xde0d280fd0c76 0x27e3af80b9008d 0x21ca059c2a70165) (w 0x2a4c08b4037806e 0x45e1f484170782 0x139c23385350321 0x336c08b88ff160a))) (q (q (w 0x120441c82b7036e 0x14c0b480df000a 0x45e02b806300ba 0x5a4240801f0f6d) (w 0x45c0c980df0266 0x5a4099805d00ae 0x336c059401f81be 0x7c43940b3836e)) (q (w 0x2ca00fc0fd006e 0xde15b8cdb04a2 0x2b643f80ad1051 0x1dc04d894f02e9) (w 0x21fc41480cf015a 0x46c43f80cf0aa2 0x6c40d4800501fb 0x7c0cb883f1152)))) (q (q (q (w 0x7e439801f035e 0x45e38c84910e3d 0x270c46785ff0781 0x2edc35d80c90b06) (w 0x13942dc89f117a6 0x293407e4173803e 0x159c23681b5000a 0x5ce41f81730ac6)) (q (w 0x140d8804f01f9 0x5cc00f81a90b72 0xe9c23340fd907e 0xd43208b130896) (w 0x7c0d7812d0266 0x21cc07e80df0902 0x3f655a8878803f 0x5ce0cb801f10f6))) (q (q (w 0x5d66698401178d 0x26c51f8e630b6d 0x182408d8551071a 0x1aec0028cd3019e) (w 0x22c41481c11052 0x10940b9801f0ab2 0x16415182a48323 0x2e546e287d10c12)) (q (w 0x352c2b083dd0a4a 0x16621285830b32 0x190c0b985830321 0x2c520c8c01f084a) (w 0x342427384ed159a 0x3534786861100b2 0x7c0c888a9084a 0x65c0b986bb0902)))))) (q (q (q (q (q (w 0x9cc498405990f6 0xcbc1d784cd07e2 0x5a405482d50652 0x2c9c0328427041a) (w 0x6c41508421190e 0x67c4a78b688153 0x33c2a884330136 0x21fc41480ad0236)) (q (w 0x1445480a9036a 0x1660cb8059003e 0x7c02c8029107d 0x2a640f8cb880b3) (w 0x28f43e4836f1a41 0x2a64735880d039a 0x13c436982351d16 0x31b44e6416989d2))) (q (q (w 0x5ce13187390dbe 0x139443e81919102 0x66a0c9c4ef10fe 0x242c0af419b835e) (w 0x1fe20afc07f010a 0x58c41f41a5836a 0x64c276819b10fa 0x1dc0d2419390f6)) (q (w 0x6dc01b419b85fe 0x231c099882900a6 0x1efc0d789c3006f 0x178c48384b1107e) (w 0x1a120c9c19310fa 0x25f41e041a58d26 0x19b4332868f0c56 0x13ec3f58b0883a3)))) (q (q (q (w 0x178c052887283b7 0x29643e81930e8a 0x32920eec173111d 0x109474c81db0a4a) (w 0x210444b819a83b7 0x12040d881af1056 0x264c37681da8337 0x13940ee8ac11112)) (q (w 0x21f40cd80a50016 0x270c5eb419b8326 0x21f40cd81e11876 0x16f4444419b89ca) (w 0x16f442341db9326 0x14845478a2503bb 0x66c0ed8c3b10f6 0x64c43e800b014a))) (q (q (w 0x178c48340a589ca 0x66e5ff85a28327 0x7820edc5d50b1d 0x7ee27281e1872e) (w 0x296052887d176e 0x16c210dc69f138d 0x3e442342218602 0x21f40f08bb68447)) (q (w 0x1962112c4e50dda 0x89e2c185d10be6 0x986438838f001d 0x21e2136c35313b9) (w 0xa2e43e82738016 0x1a3c64e8a691461 0xa562ee85f318aa 0xa5e3a289c50472))))) (q (q (q (q (w 0x21f40fdc1fb10e5 0xa9e2df8ab4853f 0xa9c27281911749 0x21f4052829f10f6) (w 0x78444641918516 0x12a457541e189ca 0x78414fc8f70602 0x294112887d0322)) (q (w 0x3364241888c83c3 0x89427281e10962 0x120a0f0c19110fa 0x1d1414a42b18962) (w 0x139434e8296852b 0x21344378f8c852f 0x7845d282b1052e 0x294112887d0322))) (q (q (w 0x6461d58876814b 0x21da0f0c41109f1 0x1d1c3fd40a5814a 0xdb40a44225895a) (w 0x1efc03088288293 0x15d417e8dcd107e 0x13940dc8541095a 0x972030c0a503f6)) (q (w 0x165c00483d50d82 0x1a542d483991ace 0x25545ea85770aea 0x1ad400585411226) (w 0x139403081c3095a 0x2cec4144009814a 0x15d441f82fd1b9a 0x1860dc84ad0a82)))) (q (q (q (w 0x5540ab811d1815 0x70c17f86af0e0a 0x294256800900c2 0x236a004c4e503f6) (w 0x2bb41c1874902f6 0x26004887c80c3 0xf02052c0b5047d 0x6e411b874314e2)) (q (w 0x31c4343853a816b 0x1d2418c41fb88ae 0x31542f981d0846f 0x976155827c83a3) (w 0x1c8a13ec9511081 0x7ac10e4297866a 0xade51a888e8563 0x2861bf83850141))) (q (q (w 0xdba0e8c6e103a1 0x153c00742bb803a 0xb1622886bb1932 0x353a168c6bb1931) (w 0x14f428242e1881e 0xdb46f942ef8a6e 0x25542d4804c85ef 0x28f2026c3490a82)) (q (w 0x11a4379844906d6 0x18411b42f988ca 0x3a438242378a2a 0x62a185c15502a6) (w 0x32d2186cbdd08b2 0x15042cd431b895e 0x20fa18ec3490236 0xcb6004887b15fa))))))) (q (q (q (q (q (q (w 0x21f419684ad10ed 0x223c52988b8866f 0x7ac13482128683 0xd960f685a483d7) (w 0x10642348cb30736 0x1c1c300890a86e7 0x1ce434e86b51636 0xe3e2f0804e8707)) (q (w 0x27ba1cac0791099 0x47c00743978bc2 0x47a1cccc9705ea 0x325c00781038206) (w 0x764007411f85ea 0x178417d88768737 0x21f419b832d0d6a 0x1d442a08a6085f7))) (q (q (w 0x3c021cec6b5072e 0xe7435083d90bc2 0x21f419b832d05f6 0xe96527888e873b) (w 0xe9e43f8a4f10e5 0xe7417d8009107e 0xe76527888485f7 0x47a1ddc741072d)) (q (w 0x21f419b86b506ea 0x182c1b98cd2823f 0x221447888a5113e 0xdce0058baf113a) (w 0x47c1b9822510f9 0x21f4004832d05f6 0x47e08f8009074e 0x20fa112c3490b35)))) (q (q (q (w 0xcdc1ec811f823e 0xe0c43f839d065a 0xcb443e8009108a 0xc04499432d823e) (w 0x2c29f8741057a 0xcdc17d811f065a 0x58c43e411f90fa 0x47463942fb823e)) (q (w 0x3f4440432d801e 0x21dc0058baf0016 0x15040de859a81fb 0x359a19bc3490236) (w 0x6f44aa8aad09c2 0xbf4258874706e7 0xdd64c5887e85fb 0xbec07e888105fa))) (q (q (w 0x21ec004887d023e 0x1b7c39c885281fb 0x34c18642fd8962 0x6d443f882909b2) (w 0x12c417e8a4d0236 0xbf643b800b0d6a 0x4e6165813902e1 0xd2409c8bc710fd)) (q (w 0x1d0415e849b179e 0x12c400582fd0a7e 0x47c00480fd10f6 0x17b207ec2fb10fa) (w 0x34c1cc411f864e 0xcc42b181a70a42 0x6bc25486b510fe 0x4e41ba88a48273))))) (q (q (q (q (w 0x4e61d584a90326 0xc9c43980df0bd9 0xe920b8c1391b16 0x5c443f833112f6) (w 0x293c43f41398272 0x4e609c883e82e3 0x64e2ee83010641 0xa7c09c42bd8272)) (q (w 0x262c014888c8597 0xaf409c82cb0682 0x221408f8d8a8053 0x221447881710756) (w 0xa61d582bd0052 0x64c420829f0729 0xa61d581390052 0x1e6439807910fd))) (q (q (w 0xa208fc5251261 0xa607e887d0012 0x95209cc4a90df9 0x4e435a8d8b0be6) (w 0x4e42ac80790bc6 0x21f407e80290442 0xa643e80fd0322 0x34c41c81b50619)) (q (w 0x22e419881a7149a 0x2c2ee890706ea 0x64408d84b10d6a 0x3f401484b10dfa) (w 0x3632004c00910fa 0x35e470340298a76 0x19fc23f40798aba 0x4e6242812c81fb)))) (q (q (q (w 0x5c62c186ab03b5 0xebc1dc80570271 0xe040d78c31091e 0x282c2428a388273) (w 0x30c42938e070772 0x1745154191835e 0x13c41dc813b1842 0x6bc36989b91cde)) (q (w 0x64e5d381908277 0x10741dc848516ad 0x14a419e8565134e 0x2d20edc1af0996) (w 0x52205ac50f055e 0x3cb44af82df049a 0x266455541498662 0x155c2058d4084ab))) (q (q (w 0xd1c30689ba853f 0x2a9215ec64d0c96 0x383477b42cb8b8a 0xa7c5c3848885f7) (w 0x336c61f42fd86f6 0x22bc3418c448643 0xd0625a850f01f2 0xeea1a3c45308f1)) (q (w 0x30a47bf43758d62 0xe0e151860b1ac2 0xe561fe8d611421 0xff42968e1d1efd) (w 0x215c656834d0696 0x373465743998546 0x22b46718262873b 0x6bc0058425144e)))))) (q (q (q (q (q (w 0x330c3828d3e84c7 0x211c11182ff096e 0x2274455851b04c6 0x24f443b42638016) (w 0xaac11543a584c6 0x1912115c5e115c6 0x2ec2f383531a16 0x1ac436f87390946)) (q (w 0x98c2de84251102 0x21f443a83a50a36 0x242c39740bb8012 0x2ec4528739100e) (w 0x21f443a851b074a 0x45205dc87f0012 0x26d42514115836a 0x16fc49e84251102))) (q (q (w 0x21f443a851b0516 0x2443b80bb0546 0x246c44640bb90fe 0x2443a8a750176) (w 0xbfc08a40bb90f6 0x8aa1d2c0f904c7 0x2bbc21f858b1296 0x1fd46bd857d18da)) (q (w 0x5ec0fb86870d16 0x14542c28a59072e 0x239c2598cc30e8e 0x3e4180417b91d6) (w 0x21fc52588eb02f6 0x21d453a80bb10e6 0x21d205dc87d0012 0x43c0c8417b8012)))) (q (q (q (w 0x10946198139021a 0xa2c0d780bb0b7a 0x21dc0d789e302f6 0x43408781928273) (w 0x4e609c887a8323 0x98a0c9c5e91e19 0x2c4238223096e 0x138c1c0834e8447)) (q (w 0x117c115c4250662 0x21dc43e82230b7a 0x2ec09c800910ea 0x1f144fd87b284c7) (w 0x399c1c08397842e 0x211c4ec84f1084a 0x98c22f800b03ba 0x2ec004887710ea))) (q (q (w 0x77609c887d096e 0x1f2c00b876f00d1 0xcc1de8217075e 0x109422f8eb3001e) (w 0x13c410186a101e2 0x27641c085bd09ca 0x21d443e83310446 0x2409c88770176)) (q (w 0xd3a034c1dd04c6 0x3c61c084250326 0x4e61c084250579 0x3c473389d909e2) (w 0x2443a82a3084a 0x2ec43e800b175e 0x21dc034887d04e6 0xe52034c87b08be))))) (q (q (q (q (w 0xdd444040f18ab2 0xcc40bd827301e2 0x21f403484b308be 0x38042ba40f18176) (w 0x64e30588570a42 0x64c18089611101 0x1a84259850f0372 0xa2c092800b175e)) (q (w 0x21f4078806902f6 0x163c55081e483bb 0x3acc6c68d7b0d82 0x143c23c86950496) (w 0x22bc4a686a10966 0x1a8407c81c31506 0x3c40ee883f0a1e 0x1a443e80bb0dda))) (q (q (w 0xe3c443406990f6 0x2ec034887d0016 0x16f411540f190ee 0x399c278839683bb) (w 0xe042de81dd13b2 0x3d7c56c41dd884a 0x149c1dc816b1a56 0x3bdc45d836b0a46)) (q (w 0x10940ee844709de 0x21dc05d85bd0702 0x3c6078800910ea 0x209a034c06910e5) (w 0x36429182fb006a 0x136445d88bd15b2 0x21d4034844709de 0x3c414580bb0012)))) (q (q (q (w 0xb6206cc87b10ee 0xcc430585bd1c3e 0x6e41ce882881e3 0x22044748741033a) (w 0x139406f833101e2 0x21f40348273149e 0x1a60bd80bb01b2 0xc2c08a80f511f5)) (q (w 0x20fc25c81c305fe 0x3c643e80d900d2 0x3c405d83990515 0x32fa08ac00910ea) (w 0x299c2bd8eed0e1a 0x1d040dc85471342 0x21f403481151102 0x21ec05d80f101b2))) (q (q (w 0x15dc285892880d3 0x12cc0dc80bb8a1e 0xab40e88c5481b3 0x1a42f1851b138a) (w 0x21cc43f887d0d42 0x14a42e9813a81e3 0x2c43c817b022b 0x30f209dc87d035e)) (q (w 0xc520b5c1af0322 0x24fc1e084090bfa 0x1e4c57f86030e62 0x34c01582af0d62) (w 0x1e4c57f82b302d6 0x1ac42f1817b0a42 0x1a443e813b1102 0xde0d780368057))))))))) (q (q (q (q (q (q (q (q (w 0xabc01b84850b55 0xac2b1833d09e2 0x3c409d88811862 0x1a443b8873035e) (w 0x198c409402b82f6 0x1a2c28781b90a76 0x21cc25989090d0e 0x21f403485e30056)) (q (w 0x5ec32b8a748057 0x18ec3698148806f 0x5ec53a80df00d2 0x3bc40a140f18056) (w 0x13942f6413b81be 0x29d419880df0276 0xac440803700d2 0x152a09dc0f102f6))) (q (q (w 0x10ec29c8bb51b7e 0x6a40d588290a8e 0x3c444086b10276 0x21f403485e3006e) (w 0x45443b402b8056 0xac3a2874b10fe 0xa2c43e817b00d2 0xdc0d78876806f)) (q (w 0x21f4034802b0e96 0x21f4015873f1102 0xe0453f402b80d2 0x3c606f8148806f) (w 0x21ca05dc4b30175 0x6a405d411594d6 0x4ee0ed88788177 0x29d443f8a4b10e5)))) (q (q (q (w 0xc5c43b414390ee 0xc04005813b00d2 0x21f40bd81250056 0x4560158067022a) (w 0x1a2423b80270781 0x27444b5836909ca 0x37c0c381a70d3e 0x2ec41488730876)) (q (w 0x50c19881150356 0x4ec14588770e96 0x5ec034887d0016 0x9e092802b0602) (w 0x2ee1e08d8d1715 0x21f403485b11101 0x4940158301004e 0x2b241a28294804f))) (q (q (w 0x17cc43e87450a36 0x19e44cd402b80d2 0x4ee1a58cb8822b 0x17dc04286390cc9) (w 0x39b2042c239056a 0x308450341438a5e 0x5ae13885a28293 0x1b3206cc74b01b1)) (q (w 0x5ee4e8868917a2 0xe920c8c4b70d91 0x9c43e883f096e 0x64441f41d190e6) (w 0x2401b88748323 0x76e71f875c806f 0x113c0ed81ed0595 0x21d41c085291336))))) (q (q (q (q (w 0x45401b8009004e 0xe04015884d006f 0x21f40058841108e 0x24013887503a2) (w 0x21fc28d80ac8057 0x2443a8529041a 0x7441458381006e 0x21cc015800910ea)) (q (w 0x178c0c8402b9102 0x1a4013802b0e7e 0xbfc2d8403790fa 0x9c01580371082) (w 0x2ea01bc87d00d2 0x12dc37e40ad8d1e 0x1a4110887c8177 0x21f401580690176))) (q (q (w 0x1a2015c873006e 0xac43e887701b2 0x1774027402b90e6 0x21d453a806910fa) (w 0x20fa01bc02b0012 0x10d44704027804e 0x6d42bb857d1af6 0x12e4034874b09ca)) (q (w 0xdc43b887d004e 0xac4c58a74809f 0x13c440800910ea 0x9c25c80690dfa) (w 0x2601b887710fa 0x51a013c03f11bd 0xe41d7402b848a 0xf2c1c5403780ae)))) (q (q (q (w 0x2c24063852b0f9e 0x109457e8a2713c6 0x244f8887b035e 0x15c1d740399102) (w 0x6144f1403f870a 0x6bc004860b15fa 0x21dc01c888110f6 0x37c6274039907e)) (q (w 0x2d5c4f189f31cf6 0x2450b80670b9a 0x9c108404f835e 0x1eac16a87c90eca) (w 0x242e68aa70dee 0xa4c7418c56804f 0x5dc1988ade80d3 0x1a433480df1482))) (q (q (w 0x242e680670da6 0x2400289848177 0x21d2063c03910fe 0x304208ac009000a) (w 0x4520a3c1ad090e 0x31e01c80c704be 0x22c401c871304d5 0x14063889500aa)) (q (w 0x27ca063c0090072 0xda40d78b571566 0x13040188177960e 0x19c35e8039000a) (w 0x61600480c70b9a 0x1e1c09a80d51d35 0x16e02d8b57174e 0x1544588135835e)))))) (q (q (q (q (q (w 0x140638185112a 0x30a063c0090072 0x17041c089fb03d2 0x45400489f3084a) (w 0x31c01c803108be 0x22c2061c1af0012 0xc4061889500be 0x30e0048039000a)) (q (w 0x3a5433b86f10095 0x14d43068bf31412 0x2e9c4f189f309d2 0x242e08425007e) (w 0x237a01fc895035e 0x1f5c3e385db1456 0x17045d384cb1862 0xfc0d783810012))) (q (q (w 0x117c00287130186 0x2406380390062 0x140278894807f 0xe04144404b8012) (w 0x24018804b00be 0xc08983f88097 0x19c0bb8894809f 0x32a061c0090b82)) (q (w 0x16c521841d0abe 0xfc02580c30702 0x130401880c70b82 0x2435e8039000a) (w 0x1064521403990ee 0xe441f403f86fa 0x12e2748b888073 0x21e200bc0171355)))) (q (q (q (w 0x2bb443f405b8d76 0x10545cd40c381a6 0xa1c2a082c4818f 0xdec2a083b68197) (w 0x21fc6e183690752 0xe400485c700b6 0x52a063c039018e 0x7820a5c419083e)) (q (w 0x1e343ca85810fd6 0x299423383cb039e 0x2c4c1608c070896 0x242e382f7006e) (w 0x1740a5403781be 0x4cc606803700ae 0x156443980df025a 0xb7a01bc0c70072))) (q (q (w 0x164c37d81c91352 0x1a942c185d50cb2 0x23320a5c0df06d2 0x11a41ac835d1d42) (w 0x5de06f8e5908ce 0x72416f8eb105b5 0x175420c85930f16 0xdac0a586a50b06)) (q (w 0x37342bc817706d2 0x20a428a89c30a82 0x171c2ac888110f2 0x37c0d581a90012) (w 0x31c01b887f10e6 0x306201bc8750072 0x4bc62e810b06f6 0x2bb46e180d306d2))))) (q (q (q (q (w 0x632063c067094e 0x179c19383690d4a 0x112c3238e6108ce 0x3434589827104de) (w 0x3d9c006803b0a02 0x724302887301be 0xa8c61581cd0396 0x31a006c0090b8e)) (q (w 0x21e400688750d76 0x21fc0048039006e 0x6e428787e6801b 0x2435e874d094e) (w 0x348c55540378dda 0xfd431f83fb0fba 0x2d44374897b0f92 0xcc4088891f141e))) (q (q (w 0x117c063c6d3063e 0x21520a5c0371136 0x139426280c108ee 0x25ec41687eb09ea) (w 0x6ac0888c530e9a 0x226c369814b0662 0x156435e845f006e 0xde37680090b8e)) (q (w 0x112c0e78f1d0cf5 0x17458982c1180e 0x37c096813300ae 0x3406386d3063e) (w 0x223c2ea8b5c8297 0xdc0a58177915a 0x340a0a5c039001a 0x277c41584c51b9a)))) (q (q (q (w 0xd2c5c68b251422 0x314c3a686e906b6 0xc7c19881ab07ca 0x171c2ac86bd0da6) (w 0xe400680370dda 0x5dc0a581a90012 0xde01c800d006e 0x34c06a8b0f004d)) (q (w 0x117c03383f9025e 0x3bb4177402788a2 0x9c0858a9518e6 0x1b4c034831f00b6) (w 0xe4253845100ce 0x242e3800d006e 0x9c16488ac804f 0x2ec43940278072))) (q (q (w 0x52e5bc8bc68177 0x2c1437782c11c51 0x10646598b131eae 0x8740e68dc10076) (w 0x171c0a582931856 0x37c52082971196 0x2ec4478b2f0012 0xdc033800d004e)) (q (w 0xb0404f400d90ea 0xc243d387911416 0x4b43db805700ba 0x30c013c60b0266) (w 0xac06187b6806f 0x182c00485c7006e 0x107c13f8962806f 0x2dcc1a688dd0832))))))) (q (q (q (q (q (q (w 0xac013409f8b8e 0xdc43980df0f6e 0x242e38559013e 0x1743fe40278c16) (w 0xb7a01bc13300ae 0x2ee0048cdd0c62 0x20dc28782ef188d 0x10a405d80d315da)) (q (w 0x171c74a802b082a 0x30e253860b0012 0x3401c802710e9 0x167c58e85a0804f) (w 0xb641ac88d68297 0x39fc0a586770cde 0x27c30581778b8e 0x21ca0c2c0090ab2))) (q (q (w 0x34c06f887f15da 0x37c4394185830a 0x61401580c30176 0x30e30580090b8e) (w 0x5de30581770011 0x1d940c2c38511bd 0x36c06a812b031b 0x1eac3e4817701be)) (q (w 0x182c0048e7f0b8e 0xe4061887482ef 0x2ea013c027001a 0x9c440402b8056) (w 0x2ee19887b6804f 0x2ee05d80df018d 0x1b4c18f8a8502ed 0x3401388810176)))) (q (q (q (w 0x2ee1c28364804f 0x2fb2015c60b0055 0xa8c66985bb083e 0x1d9c4078113180e) (w 0x1ffc18487ab07f6 0x2ec033812f0056 0x156404f85c70c16 0x137c61540c38012)) (q (w 0x3543b282a31cfe 0x156404f80c301b6 0x242e3860b0176 0x9c00680391102) (w 0x15443f400d822a 0x156004800d004f 0x27e3ce8d6b0ebd 0x1204677805f1171))) (q (q (w 0xc241c18de08177 0x19dc33782d911ba 0x29240158add0712 0x15405d860b07fa) (w 0x2400685c70072 0x282c31e83b08057 0x1e9c15d84f51a62 0x44437487c90fd6)) (q (w 0x2419885c7000e 0x22b2061c5e90bd6 0x7240618cef02e2 0xb6416f85e70582) (w 0x15641988f2d09b2 0x30e0048a410902 0x3ce410e826f1c6d 0x4bc086809f0f4e))))) (q (q (q (q (w 0x19c04fc2971d96 0x2452085c70186 0x29246d488ba8187 0x27e433b867917e6) (w 0x3cb426c82d90bd2 0x30c086c3810662 0x3401c85590056 0x12140948a068057)) (q (w 0xe04305838913fa 0x1c01c80bb00aa 0x36c00485c7001a 0x206c1d640558056) (w 0x19a4061c9ab0fae 0x45600485c7000e 0x31c6298ac312f5 0x171c00383310222))) (q (q (w 0x95a063c6d30012 0x30c36b841f0bd2 0x19c2e38007022a 0x220201fc009007e) (w 0x15401c8559018e 0x21fa015c00d0056 0xac004803100be 0xcbc0fa4055801a)) (q (w 0x6ac4748cc914de 0x21e2061c0090b8e 0x179c0e480c782e2 0x4461988f2d05be) (w 0x154004802b0062 0x1c4c0618828822b 0x2914191823e8187 0x754623846b0136)))) (q (q (q (w 0x31c6e6858d1b0e 0xabc2c186ab0baa 0x7144a68547051a 0x17c43c86b70a1e) (w 0x34c06180090062 0x340158039022a 0x171c520809e8137 0x1f6204fc0670012)) (q (w 0x304245867b1842 0xb4c01f86d5089a 0x36c0048c2b05aa 0x26c04f82a301aa) (w 0x154006802b0e26 0x18346938df68057 0x27f424680c114b6 0x171c00388d115b2))) (q (q (w 0x52201fc0090702 0x36c01f809b8252 0x171c0038331021a 0xfe2ac80090702) (w 0xe204fc0db0135 0xac02a800d007e 0x9d4579400d90f6 0x35447128aa31262)) (q (w 0xe042e08387134e 0x20fa015c0091482 0x7c441400d801a 0x224a01cc009110a) (w 0x21d201fc8ad000a 0x30041d64055832e 0x59c25040c18262 0x1424467893f047e)))))) (q (q (q (q (q (w 0x30e35d80c90b06 0x43643a800d10f2 0x228c08ac6a5044d 0x7c08a88988253) (w 0x2408680390252 0x21d201cc00d10f2 0x129c065410d80c2 0xc62065c10d1132)) (q (w 0x32c43f87490ca6 0x9c00688790072 0xdec56a40398012 0xda41088c5d03ce) (w 0x17cc4f38d2f0392 0x3403385cd0d4a 0x32e43c80090072 0x9644e9837b1e21))) (q (q (w 0x79428d8c5d03ce 0xbc44183690422 0x4542e88d2f0392 0x160c35285f313ce) (w 0x32c00480670b9a 0x21fc43c8039001a 0x2a7c013c009004e 0x2fc109402f90ee)) (q (w 0x20a201cc6d3166a 0x2a5421d810b1dfa 0x21ca05fc5411736 0x3431d80bf01e2) (w 0x21d402d80270da6 0x1b4c078402f805e 0x1ba47128cb8817f 0x25ec369891f079e)))) (q (q (q (w 0xf3c09d40cb8662 0xcc448f83e512f6 0x1734033873b0072 0x1b4c006863b005e) (w 0x21da017c009004e 0x38941a84039953e 0xcc44bd83cf0dd2 0x2842078c6d3123e)) (q (w 0x49c33c82831bfe 0x2b0c754863701c6 0xf3c1f2834b0196 0x1b4c48f833112f6) (w 0x2fc01c85590197 0x1c06540398c76 0xbc01c85cd153e 0x9c004800d0c76))) (q (q (w 0xe602a8008805f 0x1e440e40cb805e 0x1f5c06d80d51842 0x2e9c2e783b91bc6) (w 0x22740d78c310996 0x9ac43b40798662 0xbc013800d0c76 0x2d62a380b481c7)) (q (w 0x42e00488ad1c36 0x42c171802f1101 0x1204017800d01c6 0x42c03c40e38196) (w 0x1d0c05340798902 0x1e409a88771102 0x9c01780cb01c6 0xd3471d4027801a))))) (q (q (q (q (w 0xb0449d402f84d2 0x4b401b8b130652 0x4cc02e8057181a 0x242e0802f035e) (w 0x46728b40806f 0x1704505812f0226 0x249a03cc7910012 0x1d9c3c880790006)) (q (w 0xe01387ab0f4e 0x1e3c3bf804f008d 0x14c40f787ef0fee 0x19bc36c8eb7168a) (w 0xd3438f871b0ce6 0x9c01b85c10c32 0xe59180030012 0x21fa023c06110fd))) (q (q (w 0x11941b484e51e6a 0x21dc02388731cb2 0x21d416c8679001a 0x9c01b8003065e) (w 0x3043e4836e8007 0x28040dd8ea91cf6 0x35406d80df1cba 0x242e0802f035e)) (q (w 0x1d945058184806f 0x2504023c7a70f92 0x36c06f80370652 0x242e0802f01aa) (w 0x16841d18b0c806f 0x1d6c3cd81f11a4a 0x13e00485c100ae 0x19dc02786290261)))) (q (q (q (w 0x2df472e824305ae 0x35406d8037065e 0x242e0802f035e 0xde3e4818c805f) (w 0xd9c1a68ea90376 0x56a027c5c106c6 0x2d2c36d831109a2 0x1ec43c187a3057e)) (q (w 0xd8413483610552 0x6ac09580371d52 0x37c00485c1009e 0x1eaa03cc0d501b6) (w 0x2dda023c5c1008e 0x242e0804704d2 0x7bc3f88530808f 0x19bc36c8eb7168a))) (q (q (w 0x250430c871f0e36 0x11c0958359006e 0x242e080790652 0xbc06a80db01be) (w 0x11e194804680f3 0x1c5c1e984d30141 0x5642d0839f0746 0x4c427b8da11a4a)) (q (w 0x2c4c3f6879b0f0a 0x1704242875b0ebe 0x35406d80df0012 0x2841c2819a8143) (w 0xb5c33986770cf2 0xd9c6098243048e 0x8cc11a85c116fa 0x21ca050c009065e)))))))) (q (q (q (q (q (w 0x21fc006887700c2 0x21c16183c080c3 0x220c4e487490f5e 0x6a40308891105a) (w 0xcbc14e887f0142 0x37c069800900f2 0x18ec0138003005e 0x11446c74003801a)) (q (w 0x21d4069887710e6 0x25ec27280bf153e 0x18ec00180f10662 0x29ca001c039001a) (w 0xc1472a88d10c2e 0x269c6cd85c10a52 0x17c439402f8012 0x120401586548073))) (q (q (w 0x11c027402b8012 0x26c56c40478012 0xd9c12182d70cf2 0x36c6cd8047065e) (w 0x241c085c1000e 0xebc29781a0808f 0x49c09588d1075a 0xac01780470356)) (q (w 0xe042e0863b134e 0x15c46f402b8012 0x1e343ca87570f92 0x2b6401d8264805f) (w 0x19dc33c8d9f0b46 0xe042e081cf05b6 0x9942d1403b8012 0xb6c19a86771b3e)))) (q (q (q (w 0x1741d6801d05be 0x29041c085c10002 0xcd40ca401d8012 0x74017803b008f) (w 0x170400383811482 0x120432a80091b36 0x5ac2d3401d8012 0x27f433a844d07ee)) (q (w 0xe042e088d115b2 0x26c017c0091b36 0x18ec015801d01b6 0x242e080070702) (w 0xe013800d0006 0x760e58cdd1c91 0x45c38d86d90a61 0xd743f986050b3a))) (q (q (w 0xdfc3ff894106b2 0x7ac00e8b57070a 0x3e3400485c100ce 0xb6433b8b408057) (w 0x3bbc532403b8ffe 0x3b5c3af88df085a 0x1f243f187eb0bf6 0x2c8c4a0835d0f4e)) (q (w 0x290c62e83c5118e 0xec7c68b570056 0x19c097801d03d6 0xec19880090b82) (w 0x74033812f03d6 0x18ec02a80090b82 0xc0048027001a 0x170401b87aa803b))))) (q (q (q (q (w 0x36c06f80670012 0x24740ad402b81aa 0xc4430b84d10a62 0xd2c36d8e7f1402) (w 0xde19482bf1696 0xac0e582991c91 0x242e081eb006e 0x2402a80d500ce)) (q (w 0x760018027003a 0xee43ef81ab0189 0x238c31d89a70a52 0x290c1f58187078a) (w 0xae00483810b82 0x2ec6b18e311119 0x27e426c88770072 0x2d5c0d4855f1b52))) (q (q (w 0x238c2908415000e 0x290c1f58187078a 0x2401583810b82 0xac017809f0c76) (w 0xc00e8381000e 0x18ec00480270b82 0x37ba001c83f001a 0x234456c8a5b03d2)) (q (w 0x242e080070702 0x766f78b9e801b 0x1c1c081a705b2 0x2fea013c0090b82) (w 0xe0400c8dd9003a 0x2e400485c1000e 0xea2015c00d004e 0xbe20e84f11e92)))) (q (q (w 0xde36985d71335 0x242e68169154d 0x17340038ba30f56 0x7ac49840398012) (w 0x35445d480ab00ca 0x1f4c01c80090b9a 0x1c4d383871aa2 0xe61c080090b9a)) (q (w 0x32e410b8b751bbd 0x1f2c1c08009000e 0xfac0cc403b87f6 0x27e454c8a3d101a) (w 0x1c5538e8b03d2 0x13e1c080090b9a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1245237),(2,17114521721),(3,66527433515093),(4,983093),(5,2040039),(6,37782732329133342514913302),(9,31435023095305515644919826),(10,17114497145),(11,3320792278522472734729),(12,3099219650765100589062),(14,2109625643747749124338962987008051),(15,7933054781343073214504),(16,7969822190145161576581),(17,65288783404191010264350866),(19,309516143240260350678732808212),(20,9224385463883017076933),(21,170158299238524118616403048204272694132742),(22,633899657944423627689400148113),(23,4612154446120116338748),(24,140203840405625),(27,38388006895679900993626157),(28,314474553042884138090958782505),(29,20771459321537580722499415575827431468),(31,1035897191648772182),(32,999917878961578119),(33,574460400068223070638363279400),(34,8892253978218906919048),(35,68723033874452),(37,563012082338586711),(38,569520428266168537504627761215),(39,309518863544715403132571844649),(40,5172628524015820398903995317010484),(42,8456708182),(44,64987584768766307017072693),(45,16577650790),(47,139102516093015),(52,38387896287282397079478280),(54,79723788034088),(55,84121834545192),(56,5172611201923062654970348990144564),(57,79723788017704),(58,84121834528808),(59,84122371432488),(61,648593671881523241),(62,42374254142003659302199251840791838760),(64,9335011851588667342889),(65,1148550411634614478),(66,633902075796035834797947617425),(68,9372063008604333727829),(69,1080987070099554425),(70,7969961797884983779461),(71,108313439240333),(72,77077913267912831046582324),(74,1148544363044741160),(75,65894131807253458274287751),(77,257517825407303985466127327236),(78,62871780364736985262334088),(81,117661972242473),(82,62871005592470442862485544),(84,2535578531971291479010751478612009),(86,9261387053815192789198),(87,119860593467525),(89,8892312542607792283784),(90,140203907621077),(91,1144053407936053374),(94,103366442139700),(97,1085494518219448360),(99,1062966621054484520),(100,132506655056079),(102,5172638443557279826233088083918889),(103,139102046593040),(104,945858736152543379),(108,136905372737749),(112,2662677),(115,968391031631585332),(117,9002839860471919697972),(118,117108257235078),(119,9408839364679943987252),(121,117107988783156),(123,10268876852),(125,84122639835188),(126,1130524467246309524),(127,117108257234996),(128,10000310324),(129,118761685950597),(130,8117526754821082808372),(131,1044952223887433780),(132,224858516987950),(136,7858875981432340414484),(143,314466089934844941142948429868),(145,74357940935341591244529716),(155,7859002109165579575348),(156,20771479603947184743167787337052160048),(158,990910679573217332),(159,97868145918004),(161,572024229798273103),(162,309521583996789468911775326233),(163,3837359668728082669585),(165,272378244514564304672924205096),(175,9408839364680145313933),(176,1148538311436017716),(177,136903627317288),(184,1062976519947976744),(185,1148557009912299735),(186,2555893129225923505686543799255081),(188,959370085729984564),(189,77380587629366378151715000),(190,1148550411634335785),(193,9335169511112810332201),(195,463918594938707993),(196,1139547611097374772),(197,7969682573058819375249),(199,73753035303651215169241236),(201,37389000046402020982963664550714073129),(203,14429438073),(206,1148554810285105371),(209,309519165997400627436425879556),(210,1139540462862303411),(217,140204444491989),(233,138000320331828),(235,6936804518167793008680),(236,118761685901447),(239,11611185204),(241,11074052148),(244,57180846399558),(245,4685941425711475925000),(249,4686036006255144190012),(251,96218475716648),(252,127005338427432),(253,1013430327178879126),(254,7969822186296535294004),(255,95668719894569),(256,126455515504681),(258,70126183868674899044253736),(259,136351857418281),(260,8560307183578080985197),(261,604184864691069487791777947700),(262,6510329873),(263,633902377325978466024287625249),(268,101716034101288),(269,1153058410314793000),(271,8744716073670656098356),(274,69521425955105632337182783),(276,563003285842878544),(278,8560118003803140194344),(279,1107952036370259985),(280,8560118009300698333224),(283,1139543211977138216),(285,8523395679932774555780),(286,77380440032882045167542324),(288,8892123368331013423144),(292,4021795574921199829041),(293,1098998720098902164),(295,4686036006254808907861),(296,1085487370991141009),(297,9003029011654389751893),(298,2576175538527269997298527565873198),(301,604181237950540160848691888180),(302,6457081081462711713832),(304,6789090952341408071825),(310,9408920467960707276953),(314,468430990793498671),(315,4949380888375986721247737227378729),(316,77078282337941882249027756),(317,563012079385419817),(318,9298113859840010592280),(320,631423777017117966322830975028),(322,38388006967750691788636218),(333,563012081197359145),(335,76775054650753708889211030),(338,4990062091780815244786372289306632),(339,572019281996029993),(341,97318524297256),(342,132503030849576),(343,17114554581),(344,4169428057811411345433),(347,9372081013107238641757),(348,1121531561642491944),(355,12013690932),(358,614083547383455043128749334581),(359,136901613223976),(360,1040453574143393927),(366,563007684292026421),(368,8228180198765087563912),(370,1099002018633785491),(371,103916265316404),(372,103916265185332),(373,101715899752500),(374,846777896022474804),(376,9002857885867223187508),(377,9002839868169239298100),(378,1108007568621101203),(380,309521886191328365325746274324),(382,5152286701149998012228166157582423),(385,9150684000998402629649),(387,136351858229289),(390,4990042280206309279019211041177745),(391,1819488887564034066),(393,77078245480472634096861318),(397,1013428127551135879),(398,69521536635570074594517055),(400,72845824204919050219913352),(402,135802438254779),(406,609131789255712106652380577924),(411,8486515702584237563967),(412,12685107252),(413,139100906020916),(415,12684992564),(416,123709353820313),(417,16980090932),(419,73752592536779443186270356),(424,37783064275932384474791956),(426,9371945884229978734734),(427,71335183493280218613456948),(431,88255421988844984502124548),(441,9445746395516713492633),(451,572025879065714767),(452,4058752127208035393543),(461,972895730904744068),(464,51682885181459),(469,136905372737751),(476,224306412503116),(479,70123748560647611488903220),(488,8560027909265772159036),(493,7933059319581545537686),(496,9408771827179080302737),(498,572025878998401077),(499,8707854111820072910996),(503,4949452701289053853514785641652303),(509,224854020571180),(510,69826572378191),(514,132503634845841),(516,1130524467044843668),(520,53882311630898),(528,53330340814865),(529,563003284902903825),(539,396184641297983610593089519720),(540,9408961009154117541940),(542,572025878662987793),(545,1071984270166769830),(567,68726724927524),(568,123709488275508),(569,14295408692),(570,882795697186939013),(571,1153045214430617745),(573,73752518749803148616515732),(585,1153061708514386092),(588,77380661375799826956157078),(589,77380661330763833635692734),(590,999917878962077846),(605,76171182140351089174904980),(612,132501419229224),(613,53332153065504),(615,118761551667348),(619,8523382169133892935827),(621,968391028141760564),(622,42207532655818064186526375102639046791),(641,131955758366841),(643,986405429000274068),(644,1085494518084902952),(648,76171182113325093094850600),(651,3099161102320341663748),(665,36876001039406278252265522),(674,77380661420850671200747726),(679,127007888285736),(692,67076048461901),(706,1139547610023633084),(707,7969822190145161560196),(708,7859002107516982558760),(712,1135039063399112893),(717,69521425955105634350530710),(723,20937612838342158098752097202355773458),(724,68010194893611054185111712),(728,140204444623032),(729,77077581330138584218648710),(730,563012082338611285),(746,15638257704),(751,16175145000),(752,16712015912),(754,1117024664621465641),(760,4575283464424686731308),(770,468400752277372953),(775,9002857887516893413428),(777,37783064352511172675223568),(783,508967238280994857),(785,21104030014091880470053096371689832492),(808,4685909891720541315093),(809,1139543212379840724),(810,14362312825),(813,9113736524086650372148),(816,68010194893606654997430422),(820,4612235519711314026504),(824,8560172056894273388596),(849,2007092),(855,136903627317395),(857,12685000756),(863,37782363340203724858834988),(865,968391031027605556),(866,9445872477611964604468),(871,3542202753600629358668),(878,468425493705162760),(881,8117526774614708133940),(894,140204444623064),(895,9482766002593492795444),(898,84122438541352),(901,139100905914420),(906,9408830365177337749556),(910,828760198239789108),(912,1022420481855488052),(914,1022418281489924148),(915,1139529467276443700),(922,14429610036),(925,38388006927186405009727496),(946,222652312633348),(948,224851335888900),(949,7748326147773932134452),(950,1044959371517657128),(952,66498890031595289398247476),(955,9445872500154771898583),(956,9039940546092263465166),(958,1153060608666992819),(960,990910679572750469),(964,1148557009375387700),(969,1153061708514443439),(971,3350821),(976,3350823),(978,1148555360443424943),(980,1769946542883889170),(981,222105241501740),(982,990910129816936500),(988,8191322747111268819079),(989,1639371844329504829),(990,1112492474402766900),(1001,222657145061452),(1002,10000318516),(1005,26374619235),(1010,9002857882567748780084),(1025,8302025742199402209332),(1042,508963388580823108),(1053,68722496970784),(1054,563003282755493913),(1064,84122438606985),(1067,572019281996005463),(1068,38388006886672702141603886),(1071,626472622282310627746025013436),(1073,140203907670151),(1074,1148550408010080308),(1075,131951059804241),(1076,1035897740867674199),(1080,828746454008995975),(1104,534855082268683806469490794558),(1108,572025878663045173),(1114,139104395993140),(1115,117661972242536),(1117,56631157776466),(1120,1139548160517644476),(1121,140754468642868),(1122,69827377741886),(1125,68727060734029),(1127,9076883578784056729640),(1130,1071984270166614182),(1132,33854018585813373099032620),(1135,11953958580309222031364),(1138,51682885394454),(1140,62126433706001),(1141,1139547610023633044),(1148,15053106167432971141196),(1149,10268893316),(1150,140199410892852),(1152,8302007711854148894856),(1153,828757999954894900),(1157,17114325164),(1158,1139511871801598004),(1159,1139511871062573096),(1161,1108009217821393049),(1164,999917878962077875),(1165,16980295892),(1167,68727664902197),(1168,855768051907453070),(1169,139100570148916),(1170,8892344033167883149352),(1173,1153060609002799292),(1174,77078245480474834059698351),(1175,1121523864993734708),(1176,3320765255823988736044),(1178,7231862344207974834228),(1179,1085495068713132084),(1182,572019281996030039),(1183,14832804046),(1185,101715093651496),(1186,1841985443277717510),(1188,554003234286264407),(1189,80274080735272),(1191,9371945885879246176398),(1193,1013430326977044532),(1194,123709488152729),(1195,7859236316688711581841),(1196,1130504672546816052),(1198,16980353230),(1201,572019281996005438),(1202,1139528917520515124),(1203,950360687451996212),(1204,79172420993056),(1206,1139547611097366580),(1207,7859159749997756579892),(1209,9445746396066469290144),(1210,8523409190178209865781),(1211,70125704383946569150660660),(1213,69827377725500),(1215,132506654711860),(1216,136901614051380),(1217,136901613223960),(1219,84122639843460),(1220,138000320208948),(1222,5111771407403501696471286104228000),(1228,33854018585810625662386222),(1229,572010484829143110),(1230,4612240023311276949550),(1231,108308875313222),(1235,69825901322327),(1237,3320792278522472734724),(1238,76171329727821077353693380),(1239,38388006891177951707627582),(1240,572025879132758024),(1243,130304812490874),(1246,132503634845736),(1249,16980336855),(1255,130300517498972),(1258,959349193935314996),(1259,69827377856604),(1260,62128917299292),(1261,4686036006805437251688),(1264,77380661308242536896782496),(1265,62128917299232),(1266,62126433837088),(1267,139104396042404),(1268,9003024538847128756420),(1269,53332622934041),(1272,16107118697),(1273,62128917282848),(1274,633902378396466153429483135184),(1277,4169432591650964299855),(1279,1044959372659425413),(1282,140204578291884),(1288,38388006891177951573426236),(1292,7674633752568625463336),(1293,38387896282777701094899756),(1295,68727664943149),(1296,68727664648261),(1297,7674638264415596716168),(1298,62128917299225),(1303,114905944981512),(1305,1098981124422664244),(1310,4132561614353581309996),(1313,544979540074897433),(1315,9003056067342853505173),(1317,1139547610023633080),(1318,6510313489),(1320,75566940623001156505264275),(1322,27808430162463454560198676),(1336,1153054010859307213),(1338,8322211925),(1340,76473450493252542641373236),(1342,110621398517234025747955790),(1344,1112490274037334068),(1345,123709353918617),(1346,69827377815599),(1347,7674638252319962153096),(1351,139102651064473),(1352,972878684850667668),(1363,68725651234869),(1365,69827377872990),(1371,959350843001315380),(1372,508963937061052424),(1373,1085495066699866164),(1381,572025879736934494),(1387,468418346275381265),(1388,56630687973398),(1391,2576175538828874190838386907365422),(1401,69827377872958),(1406,62128917282841),(1409,10201341985),(1416,3837314625581896466439),(1417,387322213545590788),(1419,572010485097603104),(1427,57177356402705),(1430,22542136057878),(1433,1040453574210543748),(1439,8389361723),(1442,468430992672809039),(1445,8523595835),(1446,990910129816895621),(1447,572024229395554336),(1448,69827377455136),(1450,468427693399597064),(1451,22542136057876),(1452,468427692124020744),(1456,8117414157132810461236),(1462,68725181653069),(1463,468427692258435089),(1469,4686036006805034557527),(1473,9335151509363249086651),(1474,7231862348606625349765),(1480,314470623923253898957675675692),(1488,563017579560869933),(1489,572025878663061551),(1491,68725986926624),(1492,2271887396154698909608893827563536),(1493,76776124715054913644306484),(1494,76776124715054913040326708),(1499,138552692973661),(1502,8892267488468502978700),(1503,9445881521099734130863),(1504,139654889046108),(1507,563012079989465129),(1508,1148550411634524366),(1511,9445854496201354182809),(1513,15436030057),(1516,4685909891720541315092),(1517,9335065929974743072916),(1518,4990042280206309504203040901742740),(1520,8892375598502147031173),(1521,1148554809278136473),(1522,70126220951342823417462991),(1523,117661972242528),(1530,62129655578641),(1532,7969961814928219381908),(1533,563000534983155748),(1540,11073388584),(1543,572013784035156053),(1555,10847153946333620658216),(1557,544961945942655001),(1559,508963937195335697),(1560,563003285842878496),(1564,77380661420850669992739022),(1576,9445881521099398504670),(1581,7969714099905478328452),(1588,9335065929974743187604),(1597,69826572509201),(1598,1076487318427402390),(1604,1153061708514320556),(1607,1013428677710028948),(1614,1139543212446990500),(1619,9076798001593970188423),(1620,1130525566757953671),(1622,572025879736934462),(1628,4132561606655657492524),(1632,9076838540037728886919),(1634,122609976647877),(1636,62129789796369),(1637,1135039063399170237),(1639,9076798003793396162695),(1641,508967238012370985),(1645,8892253978219376681096),(1654,1108005919353659542),(1656,1121528813467402393),(1663,1148557009912266936),(1664,563003285440167961),(1667,9335178535360133562461),(1679,8191151596581063671950),(1687,1099010816069132484),(1691,563017029805056045),(1701,69825498677327),(1704,572025879132741702),(1706,9408961008055076266168),(1707,572025879535558743),(1708,69822142816288),(1710,17114587340),(1720,4169428084752130580505),(1725,9445746396616225054880),(1727,14228693133),(1731,8707908162163903733966),(1734,119861063303365),(1738,37782510954677715259981856),(1740,68727664525357),(1741,56630687506451),(1745,81916367994905),(1746,118207768879236),(1749,68722496839697),(1750,563017029335531597),(1757,9335178535360133865660),(1763,68727664771117),(1766,123709689569425),(1769,123315045791160495952724012),(1778,468430990793367584),(1781,563017030140936269),(1782,468427693399597124),(1787,3542193746401240399948),(1797,8744770122914773704864),(1799,572025878663061566),(1800,2576175541549842782730036271595564),(1801,140203907670182),(1802,9076870068535266394247),(1804,8523368657784918974599),(1806,37783101318059662709833774),(1809,9445881521099197178046),(1811,116561924366485),(1828,468400752277356569),(1832,69827377856572),(1845,68723436593188),(1847,572024229798355023),(1849,8302025743299115614368),(1855,8523726907),(1856,468418346275381273),(1858,68726725271643),(1861,68726724976693),(1873,4612235519711716900941),(1875,108308875436111),(1876,222109872152620),(1881,120960776315013),(1889,121502545084448),(1890,1139540463667921060),(1893,391835709247488007),(1899,468412297619251205),(1908,572025877991931983),(1910,15101305038),(1913,68725584339004),(1926,508966138500743209),(1929,1139547610023706840),(1943,468400752277233669),(1945,141304223629408),(1951,7305658333200229924999),(1958,140203907670214),(1979,1139544861982810300),(1983,4685981960860659482665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2598879 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1cec01b80651751 0x269c1c38d510072 0xe0400485cd000e 0xa4413a8360806f) (w 0x1bdc30e89488073 0xfec1d981e91032 0x242e6804f0076 0x3b1201bc0370702)) (q (w 0x3a01dc5d50b06 0x2d34662804f994e 0x288a02bc4511b1a 0x13c447c405d8556) (w 0x1965d08d3680c3 0x13940e485e707cd 0x1e65538e6b1d16 0x3142023c04706a1))) (q (q (w 0x70c4ba408793ea 0x1ddc1b9409f8006 0x29e08d80028143 0x21e2178543010d) (w 0x21dc43c809f10e9 0xdc40698346813f 0x23ec69780470cc2 0x247c2f383cf037a)) (q (w 0xf942728349069a 0x1954369833112f6 0xc25a86ab0902 0x27c43b863b0012) (w 0x35ec6c340478a9e 0x13942f381bd12e6 0x1954198897b1ca2 0x1d3400184b50902)))) (q (q (q (w 0x1c4c00486bd00be 0x21dc2c185d5008e 0x21c0414047813e 0x175444080838e86) (w 0x6a40e38968810f 0x2ae441440ab8006 0x1af40a882cd00a6 0x2ac47d80030012)) (q (w 0x34c64789ad06d2 0x27c443d83310222 0x17c2c185d50caa 0x2425a854f0d56) (w 0x120443b8047010e 0x22023c003013e 0x27c240804717ce 0x135c23d404790f2))) (q (q (w 0x2f9470c800f01da 0x175443a84ab08a2 0xc355854f0b06 0x3440c7823e810f) (w 0x16cc22a815d03f2 0x160c2a786ab001e 0x82432240ab8baa 0x2ac70a860918fa)) (q (w 0x10940da88fb055e 0x160c2a7887b13e2 0x3e444086b70baa 0x12040048599008e) (w 0x2942055c003010e 0x3c11f8a0508aa 0x2ac43188cf0a12 0x153c35588810d6e))))) (q (q (q (q (w 0x8642c740ab8b06 0x179c07c814f0886 0x3944304807705fa 0xcc46ab8829036a) (w 0x14a432a88fb041a 0x160c2ea80ab0e26 0x156400186ab0a9e 0x21c2cc80470902)) (q (w 0x242c03e40778012 0x3d345e48509080e 0x6416c407d8d6e 0x66001812505ae) (w 0x226c00382dd10fd 0x2400a888f016e 0x21e4548872800f 0x1c2cc804700ee))) (q (q (w 0x19542cc804700ee 0x11c03b801f0012 0x21e4003c0090b32 0x237c07080e4808f) (w 0x605c8001006a 0xac00c801d00c9 0x3401780270002 0x117c00181250702)) (q (w 0x240038bd30662 0x1c1462d4001808e 0x3e428782e51d66 0x360de86ab096a) (w 0x195400088770006 0x223a000c8750012 0x21c5f340198112 0x435e80950032)))) (q (q (q (w 0x22000c009000e 0x643a80010caa 0x20a200cc009032e 0x46c0da80f9059a) (w 0x1b4c43c8e6f087a 0x1c00184ab0d7a 0x7600480010032 0x74013ca8f10fd)) (q (w 0x27a200ec0010006 0xdec33e8415133e 0x25540de89131ce6 0x25ec272802b88a2) (w 0x4001833110ee 0x21dc286802a806b 0xc00e803510fe 0x200cc0190002))) (q (q (w 0x7600c8009003e 0xd244508f330141 0x46c0de85410b36 0xc43f8877095e) (w 0x120400e809f000e 0x120400480550002 0x1344d7401f8002 0xf3c25784e5036a)) (q (w 0x21cc43b897b1de6 0x1c0018331123e 0x6436980010902 0x120402a801f003a) (w 0x2f4a000c0090002 0x60008009000e 0x1e004805910e5 0x81c00181b507b5)))))) (q (q (q (q (q (w 0x2400080a70d7a 0x2fe2003c877000e 0x2400086bd040e 0xc00381c3095e) (w 0xf0421a874c8033 0x1af42d485770aea 0x25542578009000a 0x5bc6dd85410006)) (q (w 0xf040cf85131c16 0xe4c0248ca90ef2 0x4744aa854103f6 0x3a407a800f0636) (w 0x1c25781c30032 0x1044c340078006 0x150448081530042 0x1a00cc11b095e))) (q (q (w 0x1e00480010b9a 0x18200ec0090caa 0x266c774803d128a 0x2a433c82c111ca) (w 0x37ac1a584e9050a 0x355c294897b1ca2 0x4945d186d31c1e 0x7e19880010006)) (q (w 0x2f244ff88fb07c1 0xc2e8858302fa 0xda015c0070002 0xac43c83810072) (w 0x21d400081c90396 0x21ec00e8331000e 0x3cbc6f682488057 0x13a458885170036)))) (q (q (q (w 0xb7c33c82c109e2 0x11bc73582d717f6 0x20a40e0845f0056 0xcc400f88810842) (w 0x21d40018125003a 0x3572015c001000e 0x5d4107807906e2 0x9ec4f284250eaa)) (q (w 0x2204015863b178e 0x21d419880f9003e 0x1af437680030ab2 0x2400e8001000e) (w 0x741a08876803b 0x435e8003040e 0x1c00488b70012 0x141c4ab83c08007))) (q (q (w 0x1aac1258d8c800f 0x242e68002803b 0x2a0419640018002 0x3fc60489430b12) (w 0x426d84510956 0x21fc02f88748007 0x1c4c5d54009804e 0xd0c460401f8ab2)) (q (w 0xd0c10f402b8002 0x8f201ac0010056 0x21f40008745096e 0x7c01bc0010d46) (w 0x21a443d401f8002 0x7e01b801f0016 0x12dc4c08cff1101 0x443a801f10fa))))) (q (q (q (q (w 0x31a407e8034803f 0x21dc25a850d17b6 0x2400080ff003e 0x48a004c87f004e) (w 0x6c04d401f8002 0x61c5ab83810262 0x1a3c015401b80ce 0x30242f985df193a)) (q (w 0x1af45d640278002 0x21fc0138001000a 0x7dc0368240800b 0x1952013c001055a) (w 0x40404005800a 0x25bc34680568057 0x270c28d847312ca 0xaa01ac00102f2))) (q (q (w 0x16002887f0012 0xae00082cf0571 0x21fc0008c090069 0xd6000887f0686) (w 0xd443f80090305 0x12a439340358002 0x443f8451006a 0x16002887c806b)) (q (w 0x1d142ee898302f5 0x24f442340378002 0xba42c240398016 0xf600088eb1496) (w 0x21d401b80391091 0x1401e88770012 0x230a01bc03510fe 0xdc42780398e72)))) (q (q (q (w 0x443f80050012 0xde00081888013 0x11e294885710f5 0x14a40238a25114d) (w 0x2401b88770016 0x1401e803510ea 0xe4440400990fe 0x4002887f0012)) (q (w 0x4167821a800b 0x3c26a8cce8013 0x136c54080eb0782 0x250c00184ab0f5a) (w 0x460486a301fe 0x1322001c00101ce 0x28cc11f40358002 0x179c390858e806f))) (q (q (w 0x44ea4039864e 0x110c13b8324807b 0xb841c8828f080a 0x1a8c0038c7d005a) (w 0xb600085d112fe 0x17540b885910b25 0x302400286ed0d46 0x24fc37140478002)) (q (w 0xabc48187a51b1a 0x3fc4ac89671502 0x11412840498002 0x74c24c40458122) (w 0x112026c5550e5a 0x23ec01e800f00d6 0x6d407f886500e2 0x388a022c001055e))))))) (q (q (q (q (q (q (w 0x1acc204862f06a6 0xabc0038d8d127e 0x42403040078002 0x199c2f386f50de6) (w 0x7fc368827904ce 0x18841f483ff0626 0x384c431817d0d6e 0x17444bf8bc91e9a)) (q (w 0x252c02e40578002 0x11cc28780ef0e2a 0x16600081bf0a8e 0x3c1bb80731709) (w 0x6dc042823f004e 0x1a8c23987351466 0x17600085df1812 0x17e16380f305e5))) (q (q (w 0x162032c697126d 0x11c25d40599b9a 0x14376858302e2 0x1b600084731812) (w 0x17a02cc2af00b1 0x288436e405f8002 0x288474040719bee 0x275c6e38a3d0792)) (q (w 0x20fa03bc5cd0da6 0x170461340038006 0x18427487a11332 0x37ac2b184cb1746) (w 0x18636985291aae 0xebc412802f002d 0x10944fd804b0702 0x11c43d89f110f2)))) (q (q (q (w 0x1c9443b8327006a 0x3fc4a1800d05da 0x4604800508be 0xe0018875107e) (w 0x12ac00e87350735 0x20fc07f86c309b6 0x802006c00110ea 0x3cfc1aa86b3005a)) (q (w 0x3fc035809309ba 0x5e00081b5053e 0x3c3200ec001156d 0x109402586111c3a) (w 0x74007801710f6 0xd2c106803d1052 0x383c294874f0692 0x3fc3898d571746))) (q (q (w 0xc24088770b9a 0x14376800d107e 0x13400340178002 0x182409c88790d6e) (w 0x3c3466988290bd2 0x109402582a30606 0x117c351887b0eaa 0x1e00080050dda)) (q (w 0x21e4414838116dd 0x22040038057008a 0x6d42e680ff002e 0x34001848110ee) (w 0x1e000883f000a 0x742728a4d1051 0x1c47d81410f02 0x26aa003c877107e))))) (q (q (q (q (w 0x2b5c21182291dae 0x20a421382a10362 0x53c0298b5504c2 0x173407f845f007a) (w 0x1b8a00bc001036a 0x24d417689670302 0x23ec0f1813706ee 0x3fc43b8007002e)) (q (w 0x14006883f0006 0x330443c40078002 0x23c1d681050702 0x3fc0a8818b00a6) (w 0x434a868b06d2 0x1dc434c813f0232 0x143c17283771006 0xf0435181c31506))) (q (q (w 0x254c25a80ff191e 0x20fc2e680070002 0x24c2001c00d0006 0xe1c4d38d5116a2) (w 0x188a003c3811bca 0x27cc4f18a1f09d2 0x30c02e400d8da6 0x21ec4f8800c802f)) (q (w 0x2d3c21e8829002e 0x1bb43a78b0316a2 0x1b4c3898877024a 0xc002805510ea) (w 0x14a44f18060801b 0x16941c481f0802f 0x30c43e985a70f3e 0x21e41c08d9b1bca)))) (q (q (q (w 0x1204376887b00fa 0x2c0c00b8881174e 0x760028877024a 0x20a434587a50e29) (w 0x13940a3847901fa 0xfa400e8afd13c6 0x133c351824b0782 0x2c0c00b888108e6)) (q (w 0x40028877024a 0x27c403e8bd2803b 0x2c0c00b8881003a 0x1424081250dda) (w 0x3424084c110ee 0x3652006c003024a 0x20ec6ac8b51023e 0x19c4d88b03174e))) (q (q (w 0x21dc00680550b9a 0x5e0028003024a 0x111418788bb0a65 0x13a423984790fa6) (w 0x27ac1d08deb09ca 0x1a8c36985291c1e 0x21e200ec001000a 0x117c58180570036)) (q (w 0x17340028481024a 0x6c0a2887a8037 0x19c5aa801d1102 0x173409284810982) (w 0x21dc00b8005001a 0x21d2006c0010006 0x5e000800d08e2 0x269c00383331421)))))) (q (q (q (q (q (w 0xc9c46a896e800f 0x8fc72881f90c4a 0x21e406385090bce 0x11cc3518a33000a) (w 0x6e00085df1812 0x1c6a881ab1751 0x21ec00d89a70702 0x21e2003c00508be)) (q (w 0x1c31d8b7b00da 0x156435183ef0372 0x42878473000a 0x220405a887a800f) (w 0x30bc02c8828803b 0x2fd4414402d8702 0x31c03685e7038a 0x7431d802d10f2))) (q (q (w 0x302428780071102 0x6c44040078002 0x17044f88bd30106 0xc00b80070b72) (w 0x1c403b4007801a 0x104200dc6d300ce 0x20446e387db0f52 0xe845a58a7d1436)) (q (w 0xfbc00d89a70a5a 0x1a8c05a88810da6 0x11cc002855908be 0x6e000863b0a1e) (w 0x25644b3802904b5 0x1d3461584770392 0x1bb435182a3060e 0x140018007024a)))) (q (q (q (w 0x21ec006850f08e6 0xc0c41487130002 0x34003801b10f6 0x400b80030d46) (w 0x2a04496825a803b 0xabc38a81c912b2 0x1a8c15183071856 0x11cc0018007024a)) (q (w 0x2204000800d0a1e 0x21ec1818829003a 0x1c00686a30036 0x173400080170006) (w 0x4fa001c87d000e 0x24fa003c00108e6 0x114409e87350736 0xc25481030002))) (q (q (w 0xac2398a80801b 0x40018c09059e 0xdc4665858e802f 0x1bb435186710e4a) (w 0x6e2398001000a 0xc2ee8065000d 0x2b45df40078002 0xabc00388fd1912)) (q (w 0x1e00080030e7e 0xad41b48a2f0cd9 0x7600085f71576 0x10a006c00d10e9) (w 0x43598339055a 0x17c007801712ee 0x178408386a31812 0x6c0008003059e))))) (q (q (q (q (w 0x178400b8c0912ee 0x5e0008003059e 0x161a003c6b1000d 0x260c2ee8107036a) (w 0xc41f84b701fe 0x78c024401b8002 0x15643a88a9111f6 0x3fc4c180050dda)) (q (w 0xc41f84b7047a 0x6e000801b0d46 0x54c0ab813711f5 0x12dc00d8877037a) (w 0xc41f898301fe 0x20f4754401b8002 0x1f4c1dc810906c6 0x39bc6188ba70c32))) (q (q (w 0xa636981af1aae 0x21e401480d910ed 0x1c440402d8016 0x5c0068005005a) (w 0x32002c01b0006 0x2c43c80171ae2 0x1443d801b0006 0x6e40c98880800f)) (q (w 0x21dc259850f0366 0x1443d85bf000e 0xc005801710f2 0x341c1ab4003801a) (w 0xd0c002c0010d46 0x1e2f98c9d0d1e 0xefc4eb400d8002 0x21fc13e801787a2)))) (q (q (q (w 0x210400a884f001a 0x302400189431096 0x1f52006c0010bbe 0x1c2c19d82ad0086) (w 0x302464e87210e4a 0x81200dc0010bbe 0xf42016c00f00ea 0x213c13e89d70072)) (q (w 0xc35180351082 0x6c43f85df1812 0x212a006c001001a 0xc00680150992) (w 0x250c41f400d8002 0x183c11f401b8002 0x8b436281f70e16 0xbe000806f0462))) (q (q (w 0x75c11681f90e15 0xbc007802d00ea 0x21fa017c00101d6 0x400d8c09121a) (w 0x5e00080168073 0x1bc11681f71205 0x302435180eb005a 0x400186ed0a22)) (q (w 0x1bb45db897a805b 0x38743378b44807b 0x2cfc37b86f913b2 0xadc01f88b304a6) (w 0x99c193803d111e 0x3dc481872505da 0x437680030d46 0x144401685b910fa)))))))) (q (q (q (q (q (q (q (w 0x302400180390dda 0xb6000800d0036 0x1444000826d1205 0xe600080031812) (w 0xb401c8001121d 0x20fc43a800d0036 0xdac2258012801b 0xbe451e8b6d1b5a)) (q (w 0x173412783330a4a 0x2f044bd8d4b0da6 0xc4398bb700aa 0x21f4000887f0c76) (w 0x2e0c11f401b801a 0x279c4bf862505ce 0xc351865314f2 0x20a2016c0010be6))) (q (q (w 0x19740a68a4d0166 0x145ee865f09ca 0x1a4c34c877d034a 0x3ddc0da87e50d1a) (w 0x17cc35180f70686 0x46c0018873005a 0x347c54340058002 0x24c03584330aa2)) (q (w 0x2c9c0078829019e 0x1cd400281c903c6 0x21f400085cd0236 0xc82002c00d0036) (w 0x1cd40b0815f10a2 0x70420285530236 0x435180f71466 0xf04219809c8037)))) (q (q (q (w 0x101411f814d19b6 0x3440e0830d02ca 0x3c00084590ed6 0xbac1738da500a2) (w 0x20d400d81df03c6 0x21fc06684ef149a 0x5435c87891116 0x342ac8003000a)) (q (w 0x448640058002 0x1cd407b82608037 0x46c5db8a4d1052 0x248c130402d8002) (w 0x2c9c414800101ee 0x46c016801b0392 0x1443e80030b9a 0x1641f8875001a))) (q (q (w 0x1a442a881e3009d 0x1c244ae87e50d0e 0xd0c39a885f0efa 0x6e00086a301ee) (w 0x159c1ac85251c21 0x16d4465829b167e 0x21fc5db86d3007a 0x109478685e70036)) (q (w 0x20fc43a887b0b92 0x543a9887300aa 0x1400685590006 0xc051400590fa) (w 0x3600280350902 0x3424080030a05 0x4fa002c83f000a 0x3600089370d2e))))) (q (q (q (q (w 0x1a002c00510f9 0x1e00085df1812 0x6e0018873176e 0x6c00b800710fd) (w 0x3024001887300aa 0x2f62003c0010bbe 0x5443988810ca2 0x1c3c6d186fe8037)) (q (w 0x2edc1a185f31256 0xc00286a309ca 0x1dc43f402d8002 0x6bc2b1852b162e) (w 0x3c653895c8073 0xbc40f18699034a 0x17cc1a182ed0f7a 0x295406987350072))) (q (q (w 0x158c2b385210a56 0x21cc02a8875005a 0x1a8c31d8007060e 0x1400d8125035e) (w 0x156404580010006 0x160018005024a 0xc9c00089cf06ad 0x16002887c800f)) (q (w 0x6e37987bb0ded 0x2202016c00310e5 0x16c40168879181e 0x2c4c0892f10ea) (w 0x20fc00080050bba 0xce4307402d90f6 0x9433840398002 0x10c118800f0202)))) (q (q (q (w 0x1a8c39a8039137a 0xbb201cc0011812 0x25b443f403d8416 0xfe00080050006) (w 0x196c01580390979 0x142ee8c09059e 0xe600080030ab2 0x3740148b131659)) (q (w 0x10e0d78b5701ae 0x1fc5de81e3006d 0x293420a8829036e 0x10c019800f0ace) (w 0x21d40698735001a 0x1774351802916ae 0x21e40d786ed176e 0xc43980050016))) (q (q (w 0x2d6441440298002 0x124c55d801d06d2 0x220437e873f097a 0xe403385c50052) (w 0xc2ee803f10f2 0x494002800b0ab2 0x7643d8001005a 0x400186a30079)) (q (w 0x3dc0da80228053 0xb676181728047 0x8e00080231219 0x144c086af0962) (w 0x178401440338002 0xde0008c09059e 0x84428804100f5 0x1d4408d855302aa)))))) (q (q (q (q (q (w 0x15645e784b10d5e 0x44c081a90c76 0x78c14084748043 0xe600080f702c2) (w 0xe400788fb1241 0xcfc359890b0132 0x407b8871017a 0x1cd44a582308073)) (q (w 0x1b2c35984bd0556 0xb3c2f080370cb6 0x400186a31812 0x7646548544807b) (w 0x260c011403f8aa6 0x20fc00286af0962 0x2edc2b340238002 0x109400180230083))) (q (q (w 0xcc0104023803a 0x1435181630046 0x86000883f003a 0x1094010891b0081) (w 0x20a2011c003003a 0x1ac401181b10072 0x8443a893d1102 0x2c4c1883f10f2)) (q (w 0x86000801d000a 0x20aa011ca7510e9 0xdc193803d11d2 0x740018559024a) (w 0x20da019c0050042 0xc9c092803d11d2 0x42ac80370686 0xf44338d008073)))) (q (q (q (w 0x49431d85590072 0xcc0028021003a 0x140058879054e 0xb40114033803a) (w 0xc43981af10fe 0x740108005084a 0x109468080331102 0x8400e800310e6)) (q (w 0x760008734800b 0x1f92010c00105e1 0x407d402d8002 0xe600086a28067) (w 0xd0a01ec00103c5 0x44c140418002 0x11600086b28087 0x22d2023c0010e49))) (q (q (w 0x41af40498002 0x13600088fc8097 0x25fa027c0010cb5 0x421c40518002) (w 0x15e000898080a7 0x3da02cc00103f9 0x45b0405d8002 0x1860008a3280bf)) (q (w 0x2aea032c0010345 0x43b6406b8002 0x1be00082ce80db 0x250a038c0011811) (w 0x400940758002 0x1e600080ea8027 0x1c7203dc0011311 0x4288407d8002))))) (q (q (q (q (w 0x600080bc80ff 0x1d2c037804f0011 0x20602b8cf08013 0x4247288ef31721) (w 0xccc46c40839ba6 0x7cc4628af30656 0x21413381fe810b 0x2bcc30485af1c2a)) (q (w 0x2ccc01e8be0810b 0x12bc08d854119da 0xf635d80c90ba2 0xa2016c9b70059) (w 0xec2ea802f0e06 0xa601c807100ea 0xbe001807500fd 0x1a342c78a470059))) (q (q (w 0xb600180390d12 0x233c5238061047d 0x1c400180088077 0x1e4c02640098bbe) (w 0x1ac713800c809b 0x151c0018a71009a 0x13ac0038ef2801b 0x1ad4256802a800f)) (q (w 0x13ac36782548057 0x6e44f0404d89e6 0x20fc01a887a80c3 0xbe42258012806b) (w 0x13cc6d68a2116da 0x23146cc86170106 0x2a1418e86d315e6 0x12bc02481c310fe)))) (q (q (q (w 0xc43985cd107e 0x21dc43d83ab10fa 0x4e2cc8035000a 0x20fc009803d10f1) (w 0x4e002887710f6 0x18c6d589b11261 0x4840498354806b 0x1cc4924027804e)) (q (w 0xd44148027001e 0x15040dc801d0696 0x12042e08a85135e 0x13cc36980070e26) (w 0xeac43e8013002e 0x8dc43f85df00e2 0x21cc002887710f6 0x14401d40178006))) (q (q (w 0xb400b88790b06 0x177c11b887f0da6 0x21ec001803900e2 0x21ea00bc00510ee) (w 0x9e00288770092 0xb61da84f300ed 0x1b4c6cc80831189 0x18142ce8a428077)) (q (w 0xd414c8aab0c26 0x26c427586bf0d9e 0x32e201ac5c300ce 0xd401ec6f31b8e) (w 0x26c4016803b0696 0x12042e18a8500ce 0x5c013887f0da6 0x21ec1d5887d0026))))))) (q (q (q (q (q (q (w 0xc439800510ee 0xd34026803c806b 0x26c4042802d0696 0x160c2e880670b9a) (w 0x1b4c01a887900b6 0x4c00b802710fe 0x21ec1d5887d0902 0xc439800510ee)) (q (w 0x1da40f6804a8027 0x13ac00d40178f2e 0x5a00dc80f0772 0x1da200bc0dd01ae) (w 0xdb41b5801b1b36 0x1b4c0a18ecb030e 0x5c2b4801a804f 0x50c03385c5004e))) (q (q (w 0x20fc00588790da6 0x21fc43e80810012 0x4c48d887517ce 0x21dc43d800310e6) (w 0x17740064009800a 0x220400a874310fa 0xc43d88770012 0x1f40074009800a)) (q (w 0xdec24e8919023a 0x1c6c290866f0b3e 0x253a006c60b12c6 0x5b401040138126) (w 0x1a640cf894f0162 0x373416880930242 0x150401c89c30002 0x10643088cd2802f)))) (q (q (q (w 0x15c00c401b8b96 0x18fc15240198372 0x26bc3048e850c7a 0x1b4c3348af3118a) (w 0xe44c640218b92 0x5fc02340278006 0xcc046402d9432 0x172c01c83028067)) (q (w 0x18ec014802e806b 0xcdc00640298012 0x1544f8802910f2 0xac03a807910fa) (w 0x2431d803900e2 0x21dc41f84af0902 0x894450400d800a 0xcc11d40298b32))) (q (q (w 0xd4414802910f2 0x46c2a08881095e 0x2400685cb037a 0x640028877107e) (w 0x360028877107e 0xc435c805310f9 0x18ec001883f001a 0x3600288770012)) (q (w 0x94c2ca8ea70fa5 0x179c754814b0afe 0x2b2c75189db143e 0xe43698cad150a) (w 0x243058e7f00e2 0x25a00cc00310e6 0x17c00781210026 0x270c02085151b9a))))) (q (q (q (q (w 0x6fc2a0801d1296 0x3324414801910fe 0x2431d89f10c16 0x120402a8003002a) (w 0x1443b802b10fa 0x105400f80a48027 0xdec1c683a9015e 0x97421b86090b5a)) (q (w 0xde44148025037e 0xf7c1b48d7f17ea 0x17542c7806d0bce 0x4c43c805b0b06) (w 0x18ec4f880710072 0xac43e80030012 0x1a009c00510ee 0x93449885f10db2))) (q (q (w 0x8547bf841f0392 0xa8c73f801b19a6 0x166435e85e50c16 0x242e581eb0c76) (w 0xc439800d00ce 0x3c4c43f40078026 0x3dfc0328e488033 0x3c00882a30b96)) (q (w 0x2a141a4859b0242 0x182c2cc8e7f195a 0xbd400c81b90a82 0x1c43e86b5095a) (w 0x150400680130012 0x30e2003c00510ee 0x242c007807b00c2 0x1d0417a849b007e)))) (q (q (q (w 0x15435c887d095a 0x16642a080071102 0x1443b80090c76 0x10400b40078902) (w 0x20a40df8125060e 0x4c02d8015045e 0x1c43c800b10fa 0x21dc004800d0006)) (q (w 0xc9c56f400f800a 0x4941a583070002 0x1b4c03488cb1362 0x841a487b90b96) (w 0x19c2c1800f10fe 0x6fc2a0848100aa 0x4c02d822f1052 0x1c43c800b10fa))) (q (q (w 0x24006800310e6 0x20a2000c00510ee 0x31ec0228027005a 0x15c42b688810ade) (w 0x13c3658d550d8e 0x1c42f0806f006e 0x21dc004863b0072 0x21f400588791236)) (q (w 0x14001800117ce 0x16463d8828800f 0x12e45f1888100ba 0x21e4004883f0086) (w 0x45f3887d0016 0x3600288770006 0x387437a856910b1 0x14b4656834d0696)))))) (q (q (w 0x3e369885707fa 0x462df8c2f1051 0x267439686090c3d 0xdb40c340138da2) (w 0x2b646cd810f0eca 0xcac19987ab088e 0x5e15182b0802b 0xfa400980150ded)) (q (w 0x6e42bc84e51dda 0x446e680170a8e 0x22043a0819d0d62 0x2431d8381001e) (w 0x21f400588790046 0x1443b800717ce 0x21cc0008875001a 0x6))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h32 h44 h58 h59 h64 h78 h79 h91 h96 h100 h114 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u36 := (R (R (R Z4053 u27 27) u91 91) u100 100)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2598879 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z984 u81 81) u91 91),(R u101 Z1986 101),(R u114 Z2797 114)⟩,⟨⟨Z285,(R (R Z4064 u27 27) u91 91),Z285,Z285⟩,(R u85 Z1166 85),Z2170,(R u121 Z2932 121)⟩,⟨(R u78 Z502 78),(R (R Z1441 u91 91) u96 96),Z2358,Z3198⟩,⟨(R u78 Z717 78),(R u36 Z1773 36),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3441⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3871,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1026,Z2025,Z2837⟩,⟨⟨(R u79 Z344 79),Z4138,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u32 Z1199 32),Z2220,(R u121 Z2975 121)⟩,⟨(R u79 Z556 79),(R u85 Z1490 85),Z2382,Z3239⟩,⟨(R u79 Z773 79),(R u36 Z1824 36),(R (R Z2616 u59 59) u179 179),Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3929,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,(R Z2062 u100 100),Z2872⟩,⟨(R u1 Z420 1),(R u57 Z1245 57),(R Z2274 u100 100),Z3096⟩,⟨Z601,Z1544,(R u79 Z2415 79),Z3296⟩,⟨(R u78 Z814 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u36 Z2655 36),Z3612⟩⟩,⟨⟨⟨Z158,(R (R Z4034 u27 27) u91 91),Z158,Z158⟩,(R u85 Z1111 85),Z2135,Z2905⟩,⟨Z479,Z1315,(R u101 Z2322 101),(R u121 Z3137 121)⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3322⟩,⟨(R u114 Z928 114),(R u101 Z1938 101),(R u114 Z2688 114),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,Z992,(R u101 Z1996 101),Z2806⟩,⟨⟨(R u78 Z290 78),Z4120,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1170 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2936 121)⟩,⟨Z509,(R u21 Z1449 21),(R u78 Z2365 78),Z3206⟩,⟨(R u78 Z721 78),Z1785,(R u114 Z2583 114),Z3473⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3902 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1037,(R u36 Z2030 36),Z2841⟩,⟨⟨(R Z378 u136 136),Z4151,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1205,Z2252,(R u121 Z2979 121)⟩,⟨Z567,(R u32 Z1501 32),Z2388,Z3246⟩,⟨Z777,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2636,Z3522⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3936,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1080 21),(R u57 Z2070 57),(R Z2882 u184 184)⟩,⟨(R u65 Z446 65),(R u121 Z1280 121),(R u37 Z2281 37),Z3101⟩,⟨Z607,Z1553,Z2420,Z3304⟩,⟨Z883,(R u37 Z1908 37),Z2665,Z3639⟩⟩,⟨⟨⟨Z162,Z4043,Z162,Z162⟩,(R u21 Z1130 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2909⟩,⟨(R u78 Z486 78),Z1326,Z2332,(R u121 Z3150 121)⟩,⟨(R u79 Z660 79),Z1712,Z2467,Z3327⟩,⟨Z942,Z1958,Z2767,Z3746⟩⟩⟩,⟨⟨⟨⟨Z35,Z3820,Z35,Z35⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z2000 101),Z2814⟩,⟨⟨Z300,Z4124,Z300,Z300⟩,(R u32 Z1187 32),Z2198,(R u121 Z2940 121)⟩,⟨(R (R Z533 u15 15) u27 27),(R Z1470 u157 157),Z2369,Z3210⟩,⟨(R u79 Z754 79),Z1810,(R u114 Z2590 114),Z3491⟩⟩,⟨⟨⟨Z87,Z3911,Z87,Z87⟩,Z1041,Z2046,Z2851⟩,⟨⟨Z403,Z4163,Z403,Z403⟩,Z1220,Z2259,(R u121 Z3026 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u32 Z1513 32),(R Z2404 u15 15),Z3260⟩,⟨(R u32 Z797 32),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2643,Z3546⟩⟩,⟨⟨⟨Z139,Z4017,Z139,Z139⟩,(R Z1102 u150 150),(R u121 Z2093 121),Z2888⟩,⟨Z455,Z1294,(R u37 Z2291 37),Z3105⟩,⟨Z613,(R u79 Z1595 79),(R u79 Z2426 79),(R Z3314 u96 96)⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z1914 37),(R u114 Z2674 114),Z3651⟩⟩,⟨⟨⟨Z178,Z4049,Z178,Z178⟩,(R u21 Z1142 21),Z2154,(R u57 Z2924 57)⟩,⟨(R u78 Z492 78),Z1337,Z2343,Z3178⟩,⟨(R u78 Z704 78),(R u114 Z1755 114),Z2480,Z3412⟩,⟨(R (R Z957 u17 17) u27 27),(R u37 Z1969 37),(R (R Z2778 u50 50) u53 53),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1017,(R u36 Z2017 36),Z2824⟩,⟨⟨(R u79 Z334 79),Z4131,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u32 Z1193 32),Z2214,(R u121 Z2944 121)⟩,⟨(R u79 Z543 79),(R u85 Z1482 85),(R u78 Z2373 78),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z766 79),(R (R Z1814 u97 97) u100 100),Z2594,Z3498⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3917,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1060 85),Z2053,(R Z2858 u117 117)⟩,⟨⟨(R u1 Z408 1),Z4167,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1230 u96 96),Z2268,(R u121 Z3037 121)⟩,⟨Z597,(R u78 Z1532 78),Z2411,Z3291⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2647,Z3602⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4027,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1107 85),(R u121 Z2106 121),Z2899⟩,⟨Z469,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2311 101),(R u57 Z3117 57)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u32 Z1609 32),Z2435,Z3318⟩,⟨(R u114 Z924 114),(R u101 Z1934 101),Z2680,Z3666⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4058 u27 27) u91 91),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1156 85),Z2166,(R u57 Z2928 57)⟩,⟨(R u78 Z498 78),Z1434,(R Z2353 u14 14),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z708 78),(R (R Z1760 u97 97) u100 100),Z2485,Z3425⟩,⟨Z969,(R u37 Z1973 37),Z2793,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z985 u81 81),(R u101 Z1987 101),(R u114 Z2798 114)⟩,⟨⟨Z286,Z4114,Z286,Z286⟩,(R u85 Z1167 85),Z2181,(R u121 Z2933 121)⟩,⟨(R u78 Z503 78),(R (R Z1442 u91 91) u96 96),(R u78 Z2359 78),Z3199⟩,⟨(R u78 Z718 78),(R u36 Z1774 36),(R u121 (R u114 Z2516 114) 121),Z3443⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3895,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1029,Z2026,Z2838⟩,⟨⟨(R u79 Z346 79),Z4139,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u32 Z1200 32),Z2221,(R u121 Z2976 121)⟩,⟨(R Z562 u91 91),(R u85 Z1493 85),Z2383,Z3240⟩,⟨(R u79 Z774 79),(R u36 Z1825 36),(R (R Z2618 u59 59) u179 179),Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3930,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1077 21),(R Z2063 u100 100),Z2875⟩,⟨(R u65 Z434 65),(R (R Z1256 u17 17) u27 27),(R Z2275 u100 100),Z3097⟩,⟨Z603,(R u78 Z1545 78),Z2416,Z3298⟩,⟨(R u78 Z816 78),Z1905,Z2656,Z3613⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4039,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1112 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2906⟩,⟨(R Z480 u14 14),Z1316,Z2325,(R u121 Z3138 121)⟩,⟨(R u78 Z650 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3323⟩,⟨(R u114 Z929 114),(R u101 Z1939 101),Z2691,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,(R u65 Z21 65),(R u65 Z21 65)⟩,Z995,(R u101 Z1997 101),Z2811⟩,⟨⟨(R u78 Z291 78),Z4121,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1171 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2937 121)⟩,⟨Z512,(R u21 Z1452 21),Z2366,Z3207⟩,⟨(R u78 Z722 78),(R Z1791 u33 33),(R u114 Z2586 114),Z3475⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3907,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1038,Z2031,Z2842⟩,⟨⟨Z400,Z4152,Z400,Z400⟩,Z1214,Z2253,(R u121 (R u114 Z2980 114) 121)⟩,⟨Z576,(R u32 Z1504 32),Z2390,Z3247⟩,⟨(R u32 Z794 32),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2639,Z3524⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3937,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1081 21),(R u57 Z2074 57),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u65 Z447 65),(R (R Z1282 u81 81) u91 91),(R u37 Z2284 37),Z3102⟩,⟨Z610,(R u32 Z1557 32),(R u79 Z2421 79),Z3307⟩,⟨Z894,(R u37 Z1910 37),(R u36 Z2666 36),Z3641⟩⟩,⟨⟨⟨Z172,Z4046,Z172,Z172⟩,(R u21 Z1131 21),Z2145,Z2910⟩,⟨Z488,Z1328,Z2335,(R Z3155 u117 117)⟩,⟨(R u78 Z700 78),(R u36 Z1723 36),Z2472,Z3328⟩,⟨Z943,(R u37 Z1959 37),Z2768,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3821,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1014 u28 28) u148 148),Z2009,Z2815⟩,⟨⟨(R u79 Z331 79),Z4126,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1189,Z2201,(R u121 Z2941 121)⟩,⟨(R (R Z538 u15 15) u27 27),(R u85 Z1475 85),(R u78 Z2370 78),Z3211⟩,⟨(R u79 Z756 79),Z1811,(R u114 Z2591 114),Z3493⟩⟩,⟨⟨⟨Z88,Z3914,Z88,Z88⟩,(R u21 Z1044 21),Z2047,Z2852⟩,⟨⟨Z404,Z4164,Z404,Z404⟩,Z1221,Z2261,(R u121 Z3027 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u32 Z1515 32),(R Z2406 u15 15),Z3261⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 Z1873 37),Z2644,Z3555⟩⟩,⟨⟨⟨Z141,(R (R Z4018 u27 27) u91 91),Z141,Z141⟩,(R u85 Z1103 85),(R u121 Z2096 121),Z2889⟩,⟨Z459,Z1296,(R Z2299 u173 173),(R u57 Z3106 57)⟩,⟨Z614,(R u79 Z1599 79),(R u79 Z2427 79),(R Z3315 u96 96)⟩,⟨Z920,(R Z1931 u166 166),(R u114 Z2675 114),Z3661⟩⟩,⟨⟨⟨Z179,(R (R Z4054 u27 27) u91 91),Z179,Z179⟩,(R u21 Z1143 21),Z2158,(R u57 Z2925 57)⟩,⟨Z495,Z1338,Z2346,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z705 78),Z1756,Z2482,Z3417⟩,⟨(R (R Z960 u17 17) u27 27),(R u37 Z1970 37),(R u114 Z2790 114),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1020,Z2019,(R Z2829 u53 53)⟩,⟨⟨(R u79 Z335 79),Z4132,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1195,Z2217,(R u121 Z2945 121)⟩,⟨(R u79 Z545 79),(R u85 Z1484 85),(R u78 Z2374 78),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z767 79),(R u36 Z1819 36),Z2607,Z3500⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3922,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1062 85),Z2057,Z2859⟩,⟨(R u1 Z414 1),(R Z1232 u96 96),(R Z2270 u100 100),(R u121 Z3039 121)⟩,⟨Z598,Z1533,(R u79 Z2412 79),Z3292⟩,⟨(R u79 Z808 79),(R u101 Z1889 101),Z2652,Z3608⟩⟩,⟨⟨⟨Z155,Z4030,Z155,Z155⟩,(R u85 Z1108 85),(R u121 Z2109 121),Z2900⟩,⟨Z473,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2316 101),(R u57 Z3118 57)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u32 Z1614 32),Z2437,Z3319⟩,⟨(R u114 Z925 114),(R u101 Z1935 101),Z2682,Z3668⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4061 u27 27) u91 91),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1157 85),Z2167,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z499,Z1435,(R Z2354 u14 14),Z3186⟩,⟨(R u78 Z709 78),Z1765,Z2486,Z3427⟩,⟨Z972,(R u37 Z1974 37),Z2794,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z988 u81 81) u91 91),(R u101 Z1988 101),Z2799⟩,⟨⟨(R u78 Z287 78),Z4115,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1168 85),Z2185,(R u121 Z2934 121)⟩,⟨(R u78 Z504 78),(R (R Z1443 u91 91) u96 96),Z2361,Z3200⟩,⟨(R u78 Z719 78),(R u36 Z1775 36),(R u114 Z2579 114),Z3445⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3900,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1035,(R u36 Z2028 36),Z2839⟩,⟨⟨(R Z349 u69 69),Z4140,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1201,Z2222,(R u121 (R u114 Z2977 114) 121)⟩,⟨Z565,Z1496,Z2385,Z3242⟩,⟨(R u79 Z775 79),(R u36 Z1831 36),(R (R Z2619 u59 59) u179 179),Z3519⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3931,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1078 21),Z2064,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u65 Z440 65),(R u121 Z1268 121),Z2276,Z3099⟩,⟨Z605,(R u78 Z1546 78),(R u79 Z2417 79),Z3301⟩,⟨(R u78 Z818 78),(R u37 Z1906 37),(R u36 Z2657 36),Z3632⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4040,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1128,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2907⟩,⟨(R Z481 u14 14),Z1317,Z2329,(R u121 Z3143 121)⟩,⟨(R u78 Z651 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3325⟩,⟨(R Z930 u81 81),(R u101 Z1941 101),(R Z2698 u100 100),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1010 u28 28) u148 148),(R u101 Z1998 101),Z2812⟩,⟨⟨(R u78 Z293 78),Z4122,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1180,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2938 121)⟩,⟨Z516,(R u21 Z1456 21),Z2367,Z3208⟩,⟨(R u78 Z723 78),Z1808,(R u114 Z2588 114),Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3908,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1039,Z2035,Z2849⟩,⟨⟨Z401,Z4153,Z401,Z401⟩,Z1215,Z2255,(R u121 (R u114 Z2981 114) 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1507,Z2394,Z3258⟩,⟨Z795,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2641,Z3525⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1083 21),(R u57 Z2076 57),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u65 Z449 65),Z1288,(R u37 Z2287 37),Z3103⟩,⟨Z611,(R u32 Z1562 32),(R u79 Z2424 79),(R Z3312 u96 96)⟩,⟨Z897,(R u37 Z1911 37),(R u36 Z2667 36),Z3645⟩⟩,⟨⟨⟨Z173,Z4047,Z173,Z173⟩,(R u21 Z1133 21),Z2147,Z2911⟩,⟨Z489,Z1335,Z2340,Z3158⟩,⟨(R u78 Z702 78),(R u36 Z1727 36),Z2473,Z3352⟩,⟨Z946,(R u37 Z1960 37),Z2769,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1015 u28 28) u148 148),Z2011,Z2816⟩,⟨⟨Z332,Z4129,Z332,Z332⟩,(R u32 Z1190 32),Z2205,(R u121 Z2942 121)⟩,⟨(R u79 Z539 79),(R u85 Z1478 85),(R u78 Z2371 78),Z3225⟩,⟨(R u79 Z761 79),(R (R Z1812 u97 97) u100 100),(R u114 Z2592 114),Z3495⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3915,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1046 21),Z2051,(R Z2855 u117 117)⟩,⟨⟨Z405,Z4165,Z405,Z405⟩,Z1224,Z2262,(R u121 Z3028 121)⟩,⟨Z594,Z1518,(R Z2408 u15 15),Z3262⟩,⟨(R u79 (R u78 Z804 78) 79),(R u37 Z1875 37),Z2645,Z3559⟩⟩,⟨⟨⟨Z149,Z4024,Z149,Z149⟩,(R u85 Z1104 85),(R u121 Z2100 121),Z2893⟩,⟨Z462,Z1305,(R u101 Z2304 101),(R u57 Z3111 57)⟩,⟨Z616,(R (R Z1601 u91 91) u96 96),(R u79 Z2428 79),(R Z3316 u96 96)⟩,⟨(R u114 Z922 114),(R u101 Z1932 101),(R u114 Z2677 114),Z3663⟩⟩,⟨⟨⟨Z181,(R (R Z4055 u27 27) u91 91),Z181,Z181⟩,(R u21 Z1144 21),Z2164,(R u57 Z2926 57)⟩,⟨(R u78 Z496 78),Z1339,(R Z2351 u14 14),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z706 78),(R u114 Z1757 114),Z2483,Z3420⟩,⟨(R (R Z962 u17 17) u27 27),(R u37 Z1971 37),(R u114 Z2791 114),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,(R u36 Z2022 36),(R Z2830 u53 53)⟩,⟨⟨Z336,Z4134,Z336,Z336⟩,(R u32 Z1196 32),Z2218,(R u121 Z2973 121)⟩,⟨Z547,(R u85 Z1487 85),(R u78 Z2375 78),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z771 79),(R u36 Z1821 36),Z2613,Z3501⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3923,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1066 85),(R Z2058 u100 100),Z2862⟩,⟨(R u1 Z415 1),Z1235,(R Z2271 u100 100),Z3052⟩,⟨Z599,(R u78 Z1536 78),Z2413,Z3293⟩,⟨(R u79 Z810 79),(R u101 Z1891 101),(R u36 Z2653 36),Z3610⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4032,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1109 85),(R Z2112 u97 97),Z2902⟩,⟨Z474,(R (R Z1313 u58 58) u154 154),(R u101 Z2317 101),(R Z3129 u53 53)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u32 Z1620 32),Z2439,Z3320⟩,⟨Z926,(R u101 Z1936 101),(R u114 Z2684 114),Z3670⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4062 u27 27) u91 91),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1158 85),Z2168,(R u121 Z2930 121)⟩,⟨Z500,Z1436,(R Z2355 u14 14),Z3187⟩,⟨(R u78 Z712 78),(R u36 Z1770 36),Z2487,Z3428⟩,⟨Z981,(R Z1983 u167 167),Z2795,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3811,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z989,(R u101 Z1995 101),(R Z2803 u117 117)⟩,⟨⟨(R u78 Z288 78),Z4117,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1169 85),Z2188,(R u121 Z2935 121)⟩,⟨Z505,(R (R Z1445 u91 91) u96 96),(R u78 Z2362 78),Z3205⟩,⟨(R u78 Z720 78),Z1782,(R u114 Z2580 114),Z3447⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3901,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1036,(R u36 Z2029 36),Z2840⟩,⟨⟨Z353,Z4150,Z353,Z353⟩,(R u32 Z1202 32),Z2250,(R u121 Z2978 121)⟩,⟨Z566,Z1500,Z2387,Z3245⟩,⟨(R u79 Z776 79),(R u36 Z1834 36),Z2630,Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3933,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1079 21),(R u57 Z2067 57),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u65 Z443 65),(R u121 Z1271 121),(R u37 Z2278 37),Z3100⟩,⟨Z606,(R Z1548 u96 96),(R u79 Z2418 79),Z3302⟩,⟨Z821,(R u37 Z1907 37),(R u36 Z2664 36),Z3635⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4041,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1129,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2908⟩,⟨(R Z484 u14 14),Z1325,Z2330,(R u121 Z3144 121)⟩,⟨(R u78 Z654 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3326⟩,⟨Z936,Z1957,Z2753,Z3743⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3817,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z1011 u28 28) u148 148),(R u101 Z1999 101),Z2813⟩,⟨⟨(R Z296 u69 69),Z4123,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1182,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2939 121)⟩,⟨Z521,(R u21 Z1458 21),(R u78 Z2368 78),Z3209⟩,⟨(R u79 Z751 79),Z1809,(R u114 Z2589 114),Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3909,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1040,Z2045,Z2850⟩,⟨⟨Z402,Z4162,Z402,Z402⟩,Z1218,Z2256,(R u121 Z2982 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u32 Z1511 32),Z2399,Z3259⟩,⟨(R u32 Z796 32),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2642,Z3545⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3939,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1085 21),(R u57 Z2080 57),Z2887⟩,⟨(R u65 Z450 65),Z1293,(R u37 Z2290 37),Z3104⟩,⟨Z612,(R (R Z1579 u15 15) u27 27),Z2425,(R Z3313 u96 96)⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1913 37),(R Z2669 u50 50),Z3649⟩⟩,⟨⟨⟨Z175,Z4048,Z175,Z175⟩,(R u21 Z1140 21),Z2152,(R u57 Z2923 57)⟩,⟨(R u78 Z491 78),Z1336,Z2341,Z3168⟩,⟨(R u78 Z703 78),(R (R Z1737 u33 33) u50 50),Z2478,Z3359⟩,⟨Z955,(R u37 Z1961 37),(R (R Z2776 u50 50) u53 53),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1016,(R u36 Z2016 36),Z2823⟩,⟨⟨Z333,Z4130,Z333,Z333⟩,(R u32 Z1191 32),Z2207,(R u121 Z2943 121)⟩,⟨Z542,(R u85 Z1481 85),Z2372,Z3231⟩,⟨(R u79 Z764 79),(R (R Z1813 u97 97) u100 100),(R u114 Z2593 114),Z3496⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3916,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2052,(R Z2856 u117 117)⟩,⟨⟨Z406,Z4166,Z406,Z406⟩,Z1227,Z2265,(R u121 Z3036 121)⟩,⟨Z596,(R Z1525 u14 14),Z2409,Z3263⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1879 37),Z2646,Z3560⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4025,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1106 85),(R u121 Z2102 121),Z2894⟩,⟨Z463,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2310 101),(R u57 Z3112 57)⟩,⟨Z617,(R u32 Z1608 32),Z2429,Z3317⟩,⟨Z923,(R u101 Z1933 101),Z2678,Z3665⟩⟩,⟨⟨⟨Z184,(R (R Z4056 u27 27) u91 91),Z184,Z184⟩,(R Z1154 u151 151),Z2165,(R u57 Z2927 57)⟩,⟨(R u78 Z497 78),Z1340,(R Z2352 u14 14),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z707 78),(R u114 Z1758 114),Z2484,Z3424⟩,⟨Z968,(R u37 Z1972 37),(R u114 Z2792 114),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1024,(R u36 Z2023 36),(R Z2832 u53 53)⟩,⟨⟨(R u79 Z343 79),Z4137,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u32 Z1197 32),Z2219,(R u121 (R u114 Z2974 114) 121)⟩,⟨(R u79 Z551 79),(R u85 Z1488 85),Z2376,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z772 79),(R u36 Z1822 36),(R (R Z2615 u59 59) u179 179),Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3924 u27 27) u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2060 u100 100),Z2863⟩,⟨(R u1 Z417 1),(R u57 Z1242 57),(R Z2273 u100 100),Z3091⟩,⟨Z600,(R u78 Z1543 78),Z2414,Z3295⟩,⟨(R u79 Z812 79),(R u101 Z1895 101),Z2654,Z3611⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4033,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1110 85),Z2117,Z2903⟩,⟨Z475,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2320 101),(R u121 Z3132 121)⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2444,Z3321⟩,⟨(R u114 Z927 114),(R u101 Z1937 101),(R u114 Z2686 114),Z3689⟩⟩,⟨⟨⟨(R u78 Z284 78),(R (R Z4063 u27 27) u91 91),(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1159 85),Z2169,(R u121 Z2931 121)⟩,⟨Z501,Z1440,Z2356,Z3188⟩,⟨(R u78 Z714 78),(R u36 Z1771 36),Z2488,Z3430⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1985 101),(R u114 Z2796 114),Z3773⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
