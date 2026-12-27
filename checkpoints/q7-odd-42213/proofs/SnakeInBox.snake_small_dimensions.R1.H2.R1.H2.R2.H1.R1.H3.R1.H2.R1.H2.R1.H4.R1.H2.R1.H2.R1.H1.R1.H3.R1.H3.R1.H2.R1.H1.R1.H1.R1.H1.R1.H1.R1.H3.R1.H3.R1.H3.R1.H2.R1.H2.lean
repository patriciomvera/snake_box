import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2596370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553901154406) (lf 57349) (lf 57349)) (lf 3288719401) (lf 14832853147) (lf 3162411)) (node (lf 7379454313395251101828) (lf 68723570810925) (lf 15906414757) (lf 3342691)) (node (lf 101715094462601) (lf 1646665) (lf 1144045712696787118) (lf 1245251)) (node (lf 22542605918217) (lf 8781650092566125265038) (lf 1711436586065690716) (lf 12080144436))) (node (node (lf 4630585349) (lf 12550840499) (lf 121510733455517) (lf 3473719)) (node (lf 1204243) (lf 21475328048) (lf 9076870068535266394310) (lf 3482023)) (node (lf 86322065875085) (lf 647245) (lf 1666398938913718322) (lf 1278019)) (node (lf 8560081976655523119240) (lf 5839167571) (lf 210015244730462) (lf 14362001475))) (node (node (lf 1543577607) (lf 828761849185206420) (lf 6376087639) (lf 3211591)) (node (lf 1243039680132456466) (lf 13758963909) (lf 1117020816129196200) (lf 3391869)) (node (lf 1466531) (lf 6241755205) (lf 17114783959) (lf 1597603)) (node (lf 1417261) (lf 1531274456545771588) (lf 141304291885280) (lf 117661166649416))) (node (node (lf 1122313) (lf 4094124083) (lf 141302345490653) (lf 3490133)) (node (lf 117110136283269) (lf 98530627489893313900199942) (lf 15906480301) (lf 1179715)) (node (lf 3154452519) (lf 7449747535) (lf 2056315) (lf 16912769148)) (node (lf 3288719399) (lf 1540282755446259734) (lf 3383707) (lf 15034138710)))) (node (node (node (node (lf 1204357) (lf 16912449643) (lf 1204357) (lf 1204357)) (lf 401453) (lf 14698569883) (lf 3309867)) (node (lf 112710479093893) (lf 139100906021021) (lf 129757540286628) (lf 3457383)) (node (lf 101165338640532) (lf 12101424440460528091144) (lf 7449747505) (lf 14362542166)) (node (lf 1333091880732491784) (lf 1513254010252525640) (lf 141304224653533) (lf 117659824472116))) (node (node (lf 78582687194285503361908741) (lf 1482805) (lf 123709890928797) (lf 3391803)) (node (lf 10403094675) (lf 680003) (lf 9076870068535266164902) (lf 3539315)) (node (lf 990878240020267148) (lf 1794253) (lf 2023603) (lf 14362574934)) (node (lf 483373) (lf 5839151123) (lf 141304358887615) (lf 15435874371))) (node (node (lf 4764917767) (lf 20804157462) (lf 8523604055) (lf 3490121)) (node (lf 99516339626131) (lf 14295867589) (lf 876643) (lf 3359103)) (node (lf 29139809902597) (lf 14027432133) (lf 3080313) (lf 14228414548)) (node (lf 4094009381) (lf 117112149942421) (lf 3187075) (lf 15772221512))) (node (node (lf 92918464454791) (lf 12685107355) (lf 123709958095056) (lf 3424599)) (node (lf 1237015) (lf 127007486189767) (lf 7449927759) (lf 14362476630)) (node (lf 56627600613383) (lf 7449862223) (lf 8523833435) (lf 11274838056)) (node (lf 11142328842871013425166) (lf 1108007568553951430) (lf 3227941) (lf 136353804124246)))) (node (node (node (node (lf 1335431) (lf 138555109113976) (lf 1335431) (lf 1335431)) (lf 97318457409704) (lf 68725718605909) (lf 3391797)) (node (lf 113811198713999) (lf 139100905906333) (lf 1612349146651181094) (lf 3342701)) (node (lf 1269787) (lf 114912455614661) (lf 202317522141232) (lf 1925272)) (node (lf 128105521160359) (lf 123709085556937) (lf 1153060609606910172) (lf 15772057652))) (node (node (lf 13221568645) (lf 1387141674136010772) (lf 139103053717709) (lf 3408193)) (node (lf 14161207443) (lf 1728707) (lf 15638257833) (lf 3424633)) (node (lf 221207) (lf 1925327) (lf 1859795) (lf 16644276344)) (node (lf 1532077) (lf 14698602707) (lf 9445881521099197104318) (lf 1925315))) (node (node (lf 11208302727) (lf 101716973658265) (lf 140202833862875) (lf 3260747)) (node (lf 99516339658901) (lf 1630279) (lf 1925347) (lf 3473791)) (node (lf 99517145063557) (lf 15906480325) (lf 3080313) (lf 1835171)) (node (lf 12685025453) (lf 990909030104334484) (lf 3326211) (lf 117661971955796))) (node (node (lf 92918464454789) (lf 16845856923) (lf 140752589652176) (lf 3178845)) (node (lf 5838659591) (lf 127007083520135) (lf 69826438291535) (lf 16644178040)) (node (lf 96218610196615) (lf 14966989007) (lf 16980598971) (lf 117659019165736)) (node (lf 12819226791) (lf 1108007568553853078) (lf 3227943) (lf 1835115)))) (node (node (node (lf 873787397950718084) (lf 3959857203) (lf 123709890978005) (lf 3522869)) (node (lf 7674638247921714299016) (lf 1135011022429847708) (lf 135805726957799) (lf 3375473)) (node (lf 119857237680274) (lf 936859236700815496) (lf 1007667) (lf 1277987)) (node (lf 128105521225897) (lf 1008921229322191048) (lf 1153060608667254972) (lf 13422362691))) (node (node (lf 13221666949) (lf 103916265447573) (lf 8265136760400524181660) (lf 3547567)) (node (lf 46732801122323) (lf 46734143692805) (lf 16712016073) (lf 3539321)) (node (lf 417827) (lf 1679437) (lf 17114800375) (lf 11275624488)) (node (lf 1925295) (lf 1744981) (lf 141304359002337) (lf 16913031292))) (node (node (lf 11208417415) (lf 101716906541208) (lf 140202699612375) (lf 3211601)) (node (lf 117110136316053) (lf 47833655336967) (lf 8389500973) (lf 1278096)) (node (lf 11611185285) (lf 8707854109071898083468) (lf 1153058410315186360) (lf 1925283)) (node (lf 15906218149) (lf 52232641470487) (lf 3482023) (lf 15772319828))) (node (node (lf 92919001391241) (lf 68723570860085) (lf 15906709731) (lf 3514795)) (node (lf 118207768879239) (lf 127008023044231) (lf 140203773452463) (lf 1245219)) (node (lf 783718705347707014) (lf 16040714439) (lf 2072701) (lf 15771959336)) (node (lf 16040452239) (lf 6376087635) (lf 3424553) (lf 17047486590))))) (node (node (node (node (node (lf 155653) (lf 139653412798566) (lf 155653) (lf 155653)) (lf 401455) (lf 14967070931) (lf 3195179)) (node (lf 86321394720901) (lf 11658900734477227950124) (lf 129757943185604) (lf 3359079)) (node (lf 101715094446217) (lf 44535120453641) (lf 9372022478413690945710) (lf 1597592)) (node (lf 1333091880732508196) (lf 1712209) (lf 1711436586065690684) (lf 13087703092))) (node (node (lf 2483200005) (lf 12148170899) (lf 139103053766813) (lf 3506487)) (node (lf 1543675923) (lf 1597507) (lf 9076870068535266394278) (lf 3539313)) (node (lf 103914386186381) (lf 12175328519692063703106) (lf 2056439) (lf 1597596)) (node (lf 8560118005452542083208) (lf 6107603027) (lf 210015244632158) (lf 14362894422))) (node (node (lf 2617319431) (lf 846776247694688404) (lf 8523604059) (lf 3227975)) (node (lf 86321931657363) (lf 14295834821) (lf 1925227) (lf 3416479)) (node (lf 1859747) (lf 7315497029) (lf 16577781975) (lf 13422362659)) (node (lf 3288703013) (lf 1531274456545771540) (lf 141304291852512) (lf 15034024008))) (node (node (lf 40134925950983) (lf 8254890043) (lf 141302345490641) (lf 3539285)) (node (lf 6641530511650192507012) (lf 98531217785703672605851654) (lf 1135037413930401964) (lf 1597584)) (node (lf 56628003282983) (lf 6375989319) (lf 8523849851) (lf 17046683683)) (node (lf 7449485359) (lf 12617996332616565440534) (lf 3178773) (lf 126458199326806)))) (node (node (node (node (lf 1335429) (lf 16913358972) (lf 1335429) (lf 1335429)) (lf 401449) (lf 16846119067) (lf 3326251)) (node (lf 918828891648401540) (lf 103915996946589) (lf 129757942939812) (lf 3506535)) (node (lf 828746454143238280) (lf 1477220814650114056) (lf 7315529777) (lf 1835160)) (node (lf 101716168335525) (lf 123709085573321) (lf 141304224653501) (lf 15033860148))) (node (node (lf 9463472261) (lf 1387141674136125476) (lf 139103322218701) (lf 3277117)) (node (lf 12013707411) (lf 811075) (lf 9076870067985174806694) (lf 3252619)) (node (lf 990895282651873428) (lf 1925325) (lf 2056419) (lf 1835164)) (node (lf 10994736881380318609442) (lf 14430150867) (lf 9445881521099734106334) (lf 15436636262))) (node (node (lf 4765048839) (lf 170427658059798) (lf 8523604047) (lf 3162443)) (node (lf 117108525670547) (lf 13758931077) (lf 1007723) (lf 3383707)) (node (lf 10773096719422698307588) (lf 14832771277) (lf 3080313) (lf 14362001443)) (node (lf 7315234853) (lf 120960574963908) (lf 3227907) (lf 136352864600136))) (node (node (lf 92919001325703) (lf 12819325107) (lf 140752589668572) (lf 3473751)) (node (lf 188435) (lf 113812943986823) (lf 7449927727) (lf 1835152)) (node (lf 6912598055) (lf 7449731087) (lf 8523833403) (lf 13087604776)) (node (lf 11879702695) (lf 999917328870719638) (lf 3309861) (lf 138552827412566)))) (node (node (node (node (lf 1597575) (lf 139654620758136) (lf 1597575) (lf 1597575)) (lf 97318457409680) (lf 68725718556749) (lf 3424565)) (node (lf 113261375774854) (lf 851282596235411612) (lf 1612345298024710182) (lf 3285391)) (node (lf 120407060603027) (lf 110514274869385) (lf 202317387923504) (lf 16644243576)) (node (lf 101716705222821) (lf 114912724066449) (lf 1153060609606910140) (lf 136351522422836))) (node (node (lf 11074117765) (lf 103916265447603) (lf 121510330736797) (lf 3440961)) (node (lf 12013756563) (lf 1859779) (lf 136904835915977) (lf 3449251)) (node (lf 778263) (lf 1794243) (lf 1859763) (lf 16912711804)) (node (lf 1925293) (lf 14430134419) (lf 9445881518900173848766) (lf 16643981379))) (node (node (lf 13355786375) (lf 136901614280873) (lf 123710025162959) (lf 3293515)) (node (lf 117108525703317) (lf 47834058006599) (lf 2056427) (lf 3506559)) (node (lf 12148088997) (lf 13758931085) (lf 141303956300009) (lf 15435874339)) (node (lf 15906250925) (lf 120960574849172) (lf 3350935) (lf 15034122324))) (node (node (lf 92919001325701) (lf 1548349) (lf 1859683) (lf 3277149)) (node (lf 712727) (lf 127008023109831) (lf 69826438291503) (lf 16912613500)) (node (lf 127005338443943) (lf 16040730831) (lf 17114816731) (lf 15033761832)) (node (lf 11745419407) (lf 9076798001593970114710) (lf 3309863) (lf 1925344)))) (node (node (node (lf 1089541) (lf 3557187603) (lf 139103322218715) (lf 3359031)) (node (lf 936845489248256140) (lf 1135011022027194524) (lf 131407277777095) (lf 3408241)) (node (lf 119859250954395) (lf 1044945627757707400) (lf 811091) (lf 1335452)) (node (lf 128105521160329) (lf 941365585509941392) (lf 2089087) (lf 13423370312))) (node (node (lf 13221798021) (lf 101716973625493) (lf 9298154428528259072156) (lf 3178821)) (node (lf 46732801122309) (lf 11953832472922519257092) (lf 16712016041) (lf 3187075)) (node (lf 811043) (lf 5436448837) (lf 16712130791) (lf 12080021539)) (node (lf 1532067) (lf 51132995625029) (lf 141304358969569) (lf 17046683715))) (node (node (lf 13355901063) (lf 136351858458792) (lf 140202699579599) (lf 3375445)) (node (lf 99516339626117) (lf 56629748359175) (lf 13429788191944845393964) (lf 1335440)) (node (lf 12148056197) (lf 1695823) (lf 140754200477880) (lf 16643981347)) (node (lf 15906349229) (lf 1540282755446358086) (lf 3514795) (lf 136353669906516))) (node (node (lf 110511187435657) (lf 4094074925) (lf 15906709701) (lf 3195235)) (node (lf 83573018345606) (lf 7896134315035445444742) (lf 131407143362735) (lf 1335448)) (node (lf 1035923583015338118) (lf 13893165199) (lf 68727732019261) (lf 136350717116456)) (node (lf 8781505959783715618958) (lf 8255168603) (lf 3457321) (lf 15435915366))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16643981419) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703017) (lf 16846151899) (lf 3244331)) (node (lf 95118293082253) (lf 103916399665309) (lf 129757943185572) (lf 3408231)) (node (lf 828746454143238280) (lf 44535120437257) (lf 7449976913) (lf 13423018056)) (node (lf 1333088032240467976) (lf 5436465225) (lf 1711436586065559612) (lf 109963242962996))) (node (node (lf 4630683653) (lf 12550824083) (lf 123709890928845) (lf 3522871)) (node (lf 3422724115) (lf 565315) (lf 8781695141208057757862) (lf 3359091)) (node (lf 121506572181645) (lf 1695949) (lf 2023651) (lf 13423050824)) (node (lf 8560118009301034123400) (lf 5704933395) (lf 1720444884832075870) (lf 1835075))) (node (node (lf 4764803079) (lf 846777897163456660) (lf 69825364418639) (lf 3375433)) (node (lf 99516071190675) (lf 117111478853765) (lf 893035) (lf 3441021)) (node (lf 1351717) (lf 7315628109) (lf 2039929) (lf 13423108168)) (node (lf 4094042157) (lf 1531270608053633044) (lf 141304157634784) (lf 126457259802696))) (node (node (lf 40134925950981) (lf 11585104750433446281242) (lf 141302345474257) (lf 3359063)) (node (lf 7822230218758660702340) (lf 98531217821735768159698950) (lf 1957999) (lf 13422952520)) (node (lf 2751782919) (lf 7449731143) (lf 8389615707) (lf 17046986878)) (node (lf 3154436111) (lf 122609976631495) (lf 3293461) (lf 14362173526)))) (node (node (node (node (lf 1597573) (lf 17046683755) (lf 1597573) (lf 1597573)) (lf 97318524493969) (lf 9224371956933029675162) (lf 3457327)) (node (lf 918828892453707908) (lf 139100905971885) (lf 1892455) (lf 3539303)) (node (lf 101165338640520) (lf 1477224663142154248) (lf 202317522370640) (lf 15436284006)) (node (lf 101716705222823) (lf 114912858284177) (lf 141304224522429) (lf 126455917625396))) (node (node (lf 10000343173) (lf 1387141674136125460) (lf 123709890863261) (lf 3350935)) (node (lf 10403111059) (lf 1614019) (lf 16712016103) (lf 3375481)) (node (lf 990895282651873420) (lf 1695939) (lf 2056403) (lf 15436316774)) (node (lf 1433773) (lf 14698586323) (lf 9445881521099734106302) (lf 1925187))) (node (node (lf 9597689991) (lf 20804059158) (lf 12913288357382577635406) (lf 3195211)) (node (lf 117110136283283) (lf 14295801989) (lf 1941739) (lf 3408255)) (node (lf 10773132750418740527108) (lf 15906513101) (lf 3080313) (lf 14362632278)) (node (lf 7315365933) (lf 120960574963860) (lf 3252619) (lf 138551887888456))) (node (node (lf 110511187370119) (lf 12819325083) (lf 1153045214564942032) (lf 3490135)) (node (lf 5838659603) (lf 127008023060679) (lf 8523735119) (lf 15436218470)) (node (lf 6912532487) (lf 100949364644900102929432590) (lf 17114833147) (lf 109962437656616)) (node (lf 11879702671) (lf 1108007568553951382) (lf 3326245) (lf 139652339056726)))) (node (node (node (node (lf 1335443) (lf 139654889193596) (lf 1335443) (lf 1335443)) (lf 1466419) (lf 1567303803656110156) (lf 3473717)) (node (lf 792713258540826760) (lf 1135011022429913260) (lf 1612349146650951718) (lf 3309935)) (node (lf 120409073885339) (lf 128106595147913) (lf 1007715) (lf 16912679036)) (node (lf 101716168319113) (lf 123709085556881) (lf 1153060609606779068) (lf 138550545711156))) (node (node (lf 13221601413) (lf 101716973740197) (lf 139103053717661) (lf 3473729)) (node (lf 14161240211) (lf 1613893) (lf 136904835915945) (lf 3473785)) (node (lf 303139) (lf 1925339) (lf 1728691) (lf 17046929534)) (node (lf 1433763) (lf 14698569875) (lf 9408965512754617893054) (lf 16644595832))) (node (node (lf 11208351879) (lf 136901614280857) (lf 140202833862871) (lf 3342667)) (node (lf 99516071190661) (lf 56630151028807) (lf 1941613) (lf 3539327)) (node (lf 11342749829) (lf 15906611405) (lf 141303956185273) (lf 15436374118)) (node (lf 12684992677) (lf 1761367) (lf 3416479) (lf 126458065109076))) (node (node (lf 110511187370117) (lf 4094124085) (lf 13060772241828601151522) (lf 3211615)) (node (lf 5838659591) (lf 118211393151111) (lf 110621361574202983892762670) (lf 17046831230)) (node (lf 127004935774343) (lf 14027448463) (lf 17114816699) (lf 126455112319016)) (node (lf 16040452263) (lf 1794139) (lf 3375401) (lf 16644833400)))) (node (node (node (lf 1409359877) (lf 483379) (lf 123709890977949) (lf 3408183)) (node (lf 936845489248256136) (lf 12819316910) (lf 128108608413863) (lf 3441009)) (node (lf 981886983818403986) (lf 1044949476249747592) (lf 811059) (lf 11275567144)) (node (lf 6789194545579406164104) (lf 1008921229322190992) (lf 1720444884832075870) (lf 14227767363))) (node (node (lf 7231862348606289805445) (lf 846777897163571364) (lf 1826911) (lf 3227973)) (node (lf 1243022085866012676) (lf 11953868503918561476612) (lf 15638012073) (lf 3219847)) (node (lf 1351843) (lf 6241787981) (lf 16712130775) (lf 12080930868)) (node (lf 1925307) (lf 51132995624981) (lf 141304224751841) (lf 17047249022))) (node (node (lf 13356032135) (lf 136351858360472) (lf 1144037465621479630) (lf 3391829)) (node (lf 117108525670533) (lf 56630687948871) (lf 16980484301) (lf 11275468840)) (node (lf 6641602578041397330052) (lf 5436465223) (lf 136905708339384) (lf 16644333688)) (node (lf 15906218125) (lf 1540282755446358038) (lf 3522821) (lf 138552693194836))) (node (node (lf 110512261177481) (lf 8389107765) (lf 15906709669) (lf 3228003)) (node (lf 117657878806662) (lf 8486430125394151096454) (lf 1144045712696983758) (lf 11275534376)) (node (lf 1384489) (lf 16040845519) (lf 68727731888189) (lf 138549740404776)) (node (lf 1450033) (lf 14967087323) (lf 3506473) (lf 15772467302))))) (node (node (node (node (node (lf 1106053) (lf 16644923512) (lf 1106053) (lf 1106053)) (lf 3288703017) (lf 14967070875) (lf 3260715)) (node (lf 112710479126669) (lf 139100906021045) (lf 127558517031076) (lf 3424615)) (node (lf 84122707067016) (lf 1477224663142154308) (lf 7449976881) (lf 14228324436)) (node (lf 1333091880732508168) (lf 5436448841) (lf 1711436585126035516) (lf 116560312827956))) (node (node (lf 4630814725) (lf 837768498751226002) (lf 139103322218709) (lf 3359035)) (node (lf 10134659219) (lf 581699) (lf 9076843046387410583718) (lf 3391859)) (node (lf 846763051944411276) (lf 1679555) (lf 2023635) (lf 14228357204)) (node (lf 8560118009301034107016) (lf 6107619411) (lf 141304358887647) (lf 1835203))) (node (node (lf 2617434119) (lf 20804157478) (lf 6376054863) (lf 3457353)) (node (lf 117108257235091) (lf 13490495621) (lf 909419) (lf 3539325)) (node (lf 29140078370853) (lf 7315496973) (lf 3080313) (lf 14227767331)) (node (lf 7315267629) (lf 1531274456545656852) (lf 3162371) (lf 13422649416))) (node (node (lf 84122371432583) (lf 12819341499) (lf 1153045214564942032) (lf 3408215)) (node (lf 7822230220957683957892) (lf 118211393167559) (lf 8523735143) (lf 14228258900)) (node (lf 6912548903) (lf 5302181903) (lf 8389615675) (lf 98967321215016)) (node (lf 7449468967) (lf 135804653068439) (lf 3178789) (lf 15772336214)))) (node (node (node (node (lf 1204359) (lf 17047576702) (lf 1204359) (lf 1204359)) (lf 97318390276241) (lf 1810525) (lf 3375413)) (node (lf 113809185431687) (lf 139100905971869) (lf 1612349146651181126) (lf 3309933)) (node (lf 101165338624136) (lf 1477224663142137864) (lf 202317522370608) (lf 1245291)) (node (lf 101716168335497) (lf 123709085573265) (lf 139104127525053) (lf 12080472116))) (node (node (lf 11074084997) (lf 1387137825643986964) (lf 139103322218653) (lf 3375425)) (node (lf 12013723795) (lf 1630403) (lf 15638257865) (lf 3408249)) (node (lf 990895282651824268) (lf 1794255) (lf 2056371) (lf 1925276)) (node (lf 1417379) (lf 14295916691) (lf 9445881521099733975230) (lf 1597547))) (node (node (lf 10134560903) (lf 170427658059798) (lf 123710025195735) (lf 3244363)) (node (lf 86321931657349) (lf 7822338331541218279556) (lf 1958123) (lf 3441023)) (node (lf 11611218085) (lf 14832738501) (lf 3080313) (lf 1835043)) (node (lf 11879686309) (lf 117112082825364) (lf 3293443) (lf 139651399532616))) (node (node (lf 84122371432581) (lf 12550824091) (lf 140752589668560) (lf 3539287)) (node (lf 188423) (lf 118210990497927) (lf 8523735087) (lf 1925264)) (node (lf 88859811084653856798556166) (lf 14027448519) (lf 16980599003) (lf 116559507521576)) (node (lf 16040468655) (lf 1108003719927611542) (lf 3211559) (lf 15436873830)))) (node (node (node (lf 1597587) (lf 434227) (lf 1567320846287716428) (lf 3506485)) (node (lf 936828446616682632) (lf 1135011022429913244) (lf 13208364209366475784230) (lf 3342703)) (node (lf 102265051635858) (lf 1044949476249747652) (lf 1007699) (lf 17046896766)) (node (lf 128104447385737) (lf 123709085524113) (lf 1139548160517701820) (lf 139650057355316))) (node (node (lf 11074183301) (lf 103916265447589) (lf 139103053652125) (lf 3522881)) (node (lf 1220629) (lf 46734412161093) (lf 128108608430249) (lf 3506553)) (node (lf 319523) (lf 1053962173398220994) (lf 1126035161941164210) (lf 11274616867)) (node (lf 1532079) (lf 8043744303020015894674) (lf 141304359002361) (lf 16912449603))) (node (node (lf 13355835527) (lf 136901614182553) (lf 140202833862863) (lf 3359055)) (node (lf 117108257235077) (lf 56630687899719) (lf 8389501005) (lf 1245328)) (node (lf 12148121765) (lf 15906480269) (lf 140754200477928) (lf 1335403)) (node (lf 11611185293) (lf 52232641470535) (lf 3449251) (lf 14227955796))) (node (node (lf 110512261111941) (lf 8389107771) (lf 1892579) (lf 3318163)) (node (lf 118207768879251) (lf 127007486173319) (lf 140203773452495) (lf 1278104)) (node (lf 127005338427527) (lf 14966972615) (lf 9372081034554964132026) (lf 11275165736)) (node (lf 16040583343) (lf 6376104027) (lf 3408169) (lf 16913268860)))) (node (node (node (lf 2483101701) (lf 417811) (lf 139103053766869) (lf 3424567)) (node (lf 936845489248239752) (lf 499761) (lf 127008828350631) (lf 3457393)) (node (lf 119859250946194) (lf 1044949476249731208) (lf 679987) (lf 12080873524)) (node (lf 8560118009301034123428) (lf 1728595) (lf 210015244730478) (lf 14228676692))) (node (node (lf 1105927) (lf 846777897163571348) (lf 69825364451415) (lf 3260741)) (node (lf 1243039678052057092) (lf 117111747322053) (lf 136904835670185) (lf 3375485)) (node (lf 1368227) (lf 7315529805) (lf 17114783975) (lf 1335363)) (node (lf 1053944579064430754) (lf 51132995510293) (lf 141304291885304) (lf 116561655005256))) (node (node (lf 7305658333200028598407) (lf 1531963) (lf 1144036915530088654) (lf 3424597)) (node (lf 117110136348821) (lf 56630687883271) (lf 16980484269) (lf 12080775220)) (node (lf 1368103) (lf 6376005711) (lf 140754200363192) (lf 16912449571)) (node (lf 1433647) (lf 1540278906820018198) (lf 3547567) (lf 139652204838996))) (node (node (lf 110512261243017) (lf 8389107757) (lf 15637979301) (lf 3309923)) (node (lf 101715094462613) (lf 8486466157489704943750) (lf 1076488969238724782) (lf 12080840756)) (node (lf 26940786663461) (lf 16040714383) (lf 68726792364093) (lf 139649252048936)) (node (lf 3288719401) (lf 16846135515) (lf 3522857) (lf 136354877866086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x168240bc2d707b5 0xe841ee48198ac6 0x7540eb81269037 0x160428b83c0903b) (w 0x208628b85a0903f 0x22a411c1b7023d 0x116c1f4482586a6 0x1b2c33248278a82)) (q (w 0x124c28e824a9053 0x176c34486231057 0xf84335866d0bb2 0x186a2ecc2d702ce) (w 0x1b0c360482d8d96 0x6ac0b08246905f 0x17342f386050296 0x142e385cb0b92))) (q (q (w 0x14a429984a29063 0x20d6273859e9067 0x14d41e481530485 0x149c29685aa906f) (w 0x20ee134811e9073 0x92241ec129025e 0x21062d0883f8a32 0x175c2ed86cf0c46)) (q (w 0xf72421c6690cda 0x14b41e648458a3e 0x922424c591108f 0x2136079884b842e) (w 0xfb2427c56d0b21 0x1b2c36448518a82 0x215607983de90a7 0x210c1ee48578742)))) (q (q (q (w 0x21661d080f30892 0xfae1f5852707e1 0xf3a1f8c45305ce 0x213a42dc0e1058a) (w 0x1e543cb885d8b6e 0x148c2c8485f8f26 0x1b2436586ac90c3 0x3641e648638a96)) (q (w 0x219e25f855e90cb 0x1d9c3ca85bd04ae 0x21a63c987850f16 0x199633286cb0cb5) (w 0x1652435c6c30c61 0x1a94290486d8ada 0x9543bd46a58bc2 0xbbc02f486f84a2))) (q (q (w 0x1a24350866a80bf 0x21ce416860e90e3 0x1c4a43ac6c30cb9 0x129a43bc7050972) (w 0xbb41f7487985da 0x21f6359865e90f7 0x21fe1ed85170b39 0x1e4a15fc2bf0795)) (q (w 0x21be437876704ae 0xfaa440c56d0b25 0x221622a888385de 0x21b2443c6cb0c5d) (w 0x95c38e48898b72 0x364393488b8e62 0x14a411f488d8e3e 0x7960f28246911f))))) (q (q (q (q (w 0x1fb2448c217045d 0x1e52449c5390a7a 0x1f7a44ac7dd01b2 0x194a44bc79701b2) (w 0x6ac19186090cee 0x226e29e855a9133 0x8fa44ec7cb0f82 0xdac43f489f8446)) (q (w 0x12fc2ae436786ce 0x21fe177801886d7 0x182e0d585d30c15 0x228630886c30d5d) (w 0x229644888a38a96 0x1652453c3ab0799 0x34c3c348a9851e 0xf32446c88d01a2))) (q (q (w 0xd2418e48ab886a 0x1b0c30848ad8636 0x1d743da8018915f 0x1b2644386c88f6b) (w 0x1562443c53507a1 0x21fa458c5390b6e 0x4fc0d1487f855e 0x1acc35848b3827a)) (q (w 0x22de2a48633116b 0xf1445cc8750d5d 0x22f61d088bb8a96 0x1a0a441c44f1105) (w 0x15bc20648bf8d96 0x230e28f83c49183 0x156a304c6090355 0x10bc23848c58a72)))) (q (q (q (w 0x1dcc12b87f4918f 0x232e21788a89193 0xed61da81130819 0xf72466c8b90a8d) (w 0xdc24348cf9042 0x234e35986c491a3 0x41a46ac2c3079d 0x135424248d780f6)) (q (w 0x236e16683ce91b3 0x1614123882d0d7d 0xd3424148dd8ac6 0x1b02470c34911bf) (w 0x33c087486b90d6 0x23961a884e291c7 0x60a473c2c3090d 0x1acc33448e9828a))) (q (q (w 0xf6c475c6cf0cd3 0x16aa477c5a111db 0x1acc30f48f18ada 0x1684123861f8d9e) (w 0x23d6079824a91e7 0x181447bc6ab0b95 0x5f40bc48f9800a 0x76427148fb827e)) (q (w 0x6fa47ec483090e 0x1acc2fc48ff851a 0x23fe14388fe8bf3 0xc8c00288f70c9d) (w 0x1754360858491ef 0x240e10b822a9203 0x1212482c4dd0905 0x15c429b490789ba)))))) (q (q (q (q (q (w 0x85c1234909844a 0xa2414881be9217 0x243e0a98484921b 0x1742488c1f30125) (w 0x74c47245d18ba6 0x54c24281a7090e 0x15cc29b45d384a6 0x244e09f817891cb)) (q (w 0x19e4336491580ba 0xaea48cc623122f 0xc8c32585c90c76 0x227e064889e9237) (w 0x14da48ec5630b01 0x158c2c2491f8ade 0x248e29d85569243 0x186c4854925893a))) (q (q (w 0x188c42645e18bc2 0x92a493c66d0bb6 0x13642c149199232 0x192633c86489253) (w 0x141c2c145fd8bfa 0x21f643e86c49257 0x19842c285170785 0x185c2eb85db0d8a)) (q (w 0x172c00245db8c26 0x197c1e145cb8b9a 0x8b4362851f0bae 0x122a2e6c5db0b0a) (w 0x92a2ebc4d5028a 0x3a412646138a32 0x197e01d815c8c2f 0x17fa330c3430b01)))) (q (q (q (w 0x177c31245ff8bbe 0x6fa496c2470d8b 0x177c30c492f82e6 0x186647c81aa8bbf) (w 0x176e28c85db0459 0x91a302c6050355 0x193c19148f98a3a 0xa2c14281be8c9f)) (q (w 0xf0428b85849263 0x17562ea865d0d82 0x157232ec6a10d3d 0x1a84323469f8a76) (w 0x1b0605982268c8f 0x91c499c5190b41 0x24de041812e926b 0xf1249cc4df0909))) (q (q (w 0x1249dc487056a 0x17ea2e3c5c90b8e 0x24641ef45c98d42 0x24f628f82468bf7) (w 0x92a49fc56d0b59 0xb342434941842e 0x251628f83de9287 0x92a4a3c5e10c5d)) (q (w 0xb341e9494981d2 0x253616183ca9297 0x25404e80870731 0x253e03780968733) (w 0x186c4a8c6cb0be9 0x254e07985fa8c37 0x157a4aac2570ab9 0xeac1f6495784ae))))) (q (q (q (q (w 0x1b0c30e890a92b3 0x253e041894e92b7 0x43a4aec2690529 0x258612b895f80fe) (w 0x9024b1c2550ab9 0x6c414d496582b6 0x21cc1164297852e 0x21ce4ad86108537)) (q (w 0x51424383510909 0x18c436186110456 0x16f440a827d0542 0x95c3bf820b042e) (w 0x197c242495b8aba 0x6b44ad84e311fa 0x4fc2ae825702f2 0x8a42de880f00ba))) (q (q (w 0x127c24e853b0e2e 0xc2a24fc9250ff2 0x11a22fec1870bfa 0x10a41bb865f86de) (w 0x259e26a850e92b7 0x1e5c4b4c9630e2d 0x127e29d849d093e 0xa8243ec87d0781)) (q (w 0x57c3c5827d128e 0x14ec4b1820b0fee 0x127c2dd85b7093a 0x18c41504947924a) (w 0x184611686110d86 0x1c2a4b5c3ab079d 0x249424f85bb128e 0x1c2c464855c928f)))) (q (q (q (w 0x16ec24e853b0a8a 0x12764a38925093e 0x157a24fc4490b41 0x73c11e48c98972) (w 0x24960e985930a5e 0x1b3a4a3c4e70b39 0x11dc253496d8d66 0x6fa4b7c53b095a)) (q (w 0x114c1f4497189f2 0xec422783e892e7 0x25de15a848892eb 0x12544bcc87107bd) (w 0x25f61bc850092f7 0x124a4bfc1d7025d 0x12cc2ae49818a36 0x1a76359869c9307))) (q (q (w 0x167a4c2c6870a1e 0x125434386b30d9e 0x261e273856302ce 0x12424c4c6990a21) (w 0x112440c4985930a 0x93c28f83e29317 0x16924c6c6210cd6 0x1a8436786210c26)) (q (w 0x169634386890d66 0x147433c868b0925 0x145424746138cda 0xf7c30985fa8cdb) (w 0x3cc224898c8c27 0x1474312824e8cf3 0x169436a84910c72 0x169607984491316))))))) (q (q (q (q (q (q (w 0x1896215839108e1 0x9024c6c3030a21 0x25b4343498f88fe 0x1a26350868892db) (w 0x113c4c8c41d08d5 0x1a0e4a886829327 0xf3a471c07511c5 0x112440a495188fe)) (q (w 0xb408449958fd6 0x12b42ae4997821a 0x34412249998a76 0x234e46986b09337) (w 0x158c4cec5470b0a 0x26864c083de933f 0xf844d1c8290d59 0xf721f0c2d70a8e))) (q (q (w 0x26961d085471346 0x20624d3c8eb1035 0x22e41e149a990c6 0x135424448b98a8e) (w 0x7c402c81789357 0x26b62c9880a82f3 0x11244d3c9a71315 0x34439849af81e6)) (q (w 0x26ce02984a69363 0xf3a4dac9a30a8d 0x11dc25549b781b2 0x26ee25584c09373) (w 0x9024dec5330479 0x150c25549bf8a66 0x270e1d589b69383 0xfaa2e8c5d10009)))) (q (q (q (w 0x11541f549c5889e 0x169627385a4938f 0xe844e4c2d70c25 0x272e3ef87ed0f9e) (w 0xc724e6c6ad0a8d 0x1a7435849cf85e2 0x1ac622a88508d3b 0x2746004800701f9)) (q (w 0x18da4e9c4e70a1d 0x23ac1ee46378c72 0x23ae2b18449093e 0x25ee27382d712f5) (w 0x1a1a4eac96d0b45 0x109c1e646878d66 0x275e21e846a8d67 0x167a4ecc47b0b21))) (q (q (w 0x14ac24449db8ac6 0x16c429185b293bb 0x16ce01a88248b63 0x5e202ac0551221) (w 0x5041134179827e 0x15de2698576844f 0x13f2281c4cf0a05 0xabc17f44fd899e)) (q (w 0x13fe26784fe85ff 0xbea17ec2af05f9 0xac41db42fb855e 0xb3e15682ce876f) (w 0x14020bdc13f02f5 0x13342714501899e 0x57609e815c89c7 0x1572137c26f0d81))))) (q (q (q (q (w 0x133c4be46c18a7a 0x136e26284da904b 0xaf20b7c13702dd 0xa9415d42bd854a) (w 0xb8615382e08577 0xb8a172c2a705c9 0x131c27a42e3854e 0x11d6264847489eb)) (q (w 0x5320a5c1350295 0x14ec4c1414d826a 0x25f6079824c9223 0xd9a146c28d1249) (w 0x4d44184367888a 0x162e780049063 0x6aa014c5dd0051 0x180c0d545cf8c02))) (q (q (w 0x6ae30381aa8bbb 0x9920f4c60d03d1 0x18a413246018c4e 0x180e325832284cb) (w 0xc8a303c64d0645 0x194c191460d8ca2 0xc8e32a83228c4f 0x11d21b6c65706d9)) (q (w 0x1a0423a46298cfa 0x193633d84748c97 0x148223ac67f08e9 0x1aa429046518d4e) (w 0x180636586008a43 0x9921b6c6cb06d9 0x1b0c32842658d86 0x7a635081e88ca3)))) (q (q (q (w 0x173a014c6390051 0x1aec30145cf8d76 0x177635e85dc8c07 0x1932303c6bd0c0d) (w 0x1aac2f446398d7a 0x17c635585f08bd3 0x190a31ec6ab0c79 0x1aac31446438d56)) (q (w 0x18fe349863e8c53 0x18320d5c6930355 0x19dc2f2460d8d26 0x1633b80048bcb) (w 0x17b2313c6770c4d 0x1ec400c45ed8c5a 0xcb619680188c5b 0x62158c2b10031))) (q (q (w 0x1ebc00c42ad855a 0xa8e15180188c9b 0x62157c2af0031 0xc9c00c42b38566) (w 0xcce1998018864f 0x62329c76b0031 0x1e7c00c46558f36 0x19de3dc80188caf)) (q (w 0x6233dc7bd0031 0x1eac00c467d8f46 0x1a0638180188cff 0x62349c7a70031) (w 0x1b8c00c46a18f06 0x6639180188d4f 0xcda00bc017066d 0x3419b46a98e82)))))) (q (q (q (q (q (w 0x4e0098336801b 0x18b219bc7590d51 0x504137462d8eb2 0x19363ab864c84df) (w 0xaca151c73f0545 0x4ec32542b38286 0x11d609d84748c97 0x18a231cc13b0c71)) (q (w 0x1ce432946298276 0x19563a286548ca7 0x19da32bc7490cad 0x1d9433d46778ec2) (w 0x19f63a6867c8cf7 0x1a0233fc7550cfd 0x1d4434946818df6 0x1a8639e86a08d27))) (q (q (w 0x62353c6db0d4d 0x3c41140198e36 0x174e25d85d28d53 0x103c29889ab0b0d) (w 0x1cca355c3d3079e 0x86430c46bb84fa 0x5c3da46bd8436 0x1b0e403800d0026)) (q (w 0x922365c0f30491 0x1b8e36a86db8d8a 0x1c0e22884570025 0x8b2391c1db0b29) (w 0x1d0610b85491142 0x1d163c282d70f19 0x23c42d781f70539 0x110431347498ada)))) (q (q (q (w 0x139c3c6476b888e 0x1e6e13e871e8f07 0x21943cfc3af0559 0xa6c42647a387a6) (w 0x210c40d429b842e 0x1eae21a85988f4f 0x27a3d7c2150491 0xdc11e47b18706)) (q (w 0xe941d188f68f73 0x208e2ff81888f7b 0x18622e6c5db0b99 0x16ba0b4c16302d2) (w 0x57c0c145db8ada 0x1314263850e8c33 0x4dc09a81829143 0x249601f82b291ef))) (q (q (w 0x1a3e313868f09b5 0x1ad24c1c21f0491 0x15462a889df8b92 0x1b0a4f0c5410bb5) (w 0x51412149e388b2 0xa0c0d5862a93cb 0xa0e0b384928357 0xfbc21e80e91081)) (q (w 0x37c1e6462b87d2 0x27a61aa859493cf 0x91a4f5c2e7104d 0x4c33d49ed8a32) (w 0xf0a4f7c80f001a 0x135428649f1881e 0x27d6273848e93e7 0x2022420c8531081))))) (q (q (q (q (w 0x27de26284cb0b06 0x16124fcc4cb0b01 0x15042da49fb8ace 0x27fe0f1859e93fb) (w 0x280615482a50781 0x91249ec93d0785 0x27b44ff4a0384ba 0x14742494a0583c2)) (q (w 0x28260f0824c940f 0x27ea4fcc4c513f1 0x12424949fb84ee 0x282e1b4848e8093) (w 0x1652024c0470091 0x1682506c2430a5e 0xbb42504a0f8ad6 0x284e26a85909423))) (q (q (w 0xab24f3c3ab13cd 0x17142d74a158076 0x285609e8a14942f 0x2866168843d07d5) (w 0x1ad250dc56b0b3d 0x5c1574a1d8d12 0xcec19f881e943f 0x7fc10286088677)) (q (w 0x34009867c83ff 0xf02102c7e7002e 0x214c2d14a218746 0x28962b885969447) (w 0xfaa420c82d1081 0x2852513c0e905a2 0x1b143464a298026 0x203c00b89ee9457)))) (q (q (q (w 0x28b636a85a293df 0x902440c5b71101 0x14c42534a2f8a5e 0x38400c4a3187e6) (w 0xbbc50f4a3381be 0x20b41244a1f85ce 0x3341574a358c5e 0x216e1d5885a946f)) (q (w 0x28ca51cc2ed07d5 0x247c19b4a33819a 0x28ee15982af0282 0x129c25081f51225) (w 0xc740188316947b 0x290606683ce947f 0x13fa3dcc7b9047d 0x27844788a4383ee))) (q (q (w 0x27a64f4888093c3 0x1672522c3b30561 0x21c0974a478ac6 0x292e1b985009493) (w 0x282a526c29d0b69 0x28043ce4a0b85aa 0xb8602582e0949f 0x123a528c16b048d)) (q (w 0x1e62529c36106ba 0x295615382a5060e 0xfa252bc4d50b0d 0x23345004a5988b2) (w 0x297628b899c94b7 0x1276250849d0945 0x160a52fc5390b36 0xde417e4a6184fa)))))))) (q (q (q (q (q (q (q (w 0xe2c237449b8936 0x299632886cc94c7 0x299e29c84ff0b59 0x43a534c5bd0ab5) (w 0x16ec4624a6b80f6 0x29b61d088b8918b 0x29be03a80d5021d 0xf4a538c43d07b5)) (q (w 0x1bc1cd4a73884e 0x29de26a848a94eb 0x26da4d9c0511365 0x2404366498f931e) (w 0x1bc08749018ac6 0xac253dc0cf14f3 0x12e42ae4a7d80da 0x2a0615a89aa94ff))) (q (q (w 0xfbc1f6837705f9 0x194a541c53d0766 0xb542474a8580de 0x139c2d142d589d2) (w 0x2a26079881a950f 0x43a52bc27314ad 0x121a545c109009e 0x15ac44c4a8d8a4a)) (q (w 0x168c2d0836509de 0x2a3e414885307b6 0x1562548c981102d 0x12041e84a938a76) (w 0x14bc29a8597152b 0x33c3294a97847e 0x11dc2424a998186 0x12b423b84829537)))) (q (q (q (w 0x2a7e1d583ee953b 0x1672550c2c307a5 0xd9c1b64aa389da 0x214c41484ed05a6) (w 0xdb6438848e86cf 0xf2a552c2b50795 0x14e42ed4aa78756 0x2aae21385989553)) (q (w 0x167a4bdc3a112f5 0xf0a556c56310c6 0x91a1fcc3f707f2 0xf02557c1370272) (w 0x20b43564ab1919a 0x2ad61248ab38a96 0x11dc29b4ab7842e 0x2aee10b822c9573))) (q (q (w 0x2af61e580390799 0x285255fc8750781 0x2b06122823f0446 0x2b0e224884307c5) (w 0x155a562c0a90545 0x11ac3d24ac78972 0x1c0406787209593 0x10042038ac89597)) (q (w 0xa84495859e9593 0x18c436686bf1257 0x85c13e86510d4a 0x2b362b182ab0552) (w 0x29bc2348a75021d 0x1edc566878104aa 0x1e942dd85bd0f76 0xca41978acb1592))))) (q (q (q (q (w 0x29d63808401080e 0x29d415183b50e41 0x29d620384010816 0x2b12564c5bd08d5) (w 0x2732562c3cd01ae 0xa9c42a4acb8d4a 0xe5c52a4acf8552 0x1b842348ad18706)) (q (w 0x101c2a586b70c92 0x29d43d987a50802 0x2b4e0748ab694eb 0x20a45674ad587da) (w 0x2b5e3d0854b0d5a 0x128256cc9b507bd 0x2b6e29f84f705d2 0x2b7612881530489))) (q (q (w 0x2b1256fc6b90a95 0x22fc4fa4ac58756 0x1eec3d4854b0d5a 0xaac15385410a86) (w 0x197e229865e93eb 0x34570c0891079 0x2b8e3d682a30232 0x10f42d085611571)) (q (w 0x2b8c05680b307da 0x2ce315865f05fa 0xfa4056865f15c5 0x2ca315c4550d62) (w 0x1ae435686c510a6 0x27d431587bb0a96 0x20f404186e08167 0x2cc1d982b10232)))) (q (q (q (w 0x2dc45d40b38e7e 0xa9415480b30c57 0x11a2059cac50f3a 0x2b8a45dc4530716) (w 0x22ec1518119019e 0x41c03d86e0958b 0x2cc56280a9015a 0xaa41538ac28167)) (q (w 0xa9c1ef4ac381e6 0x1841854ac58552 0x1e82571c2a5054e 0x29d43d280b3159e) (w 0x199450040b3936a 0x341514665959e 0x103c52d49b5802e 0x296e16383189403))) (q (q (w 0x28043ce84290e41 0xfba059c7a50166 0xb0c3554ae58a86 0x21ee2a1887a8d57) (w 0x2b9e15582a70505 0x52a574c4350b2d 0x15b44654aeb8bd2 0x1b6e36d866e95db)) (q (w 0x165a059c0b30e01 0x95c1b54aef89ba 0x2bce36286ca95e3 0x41a3dcc2550f71) (w 0x2bd6067812f0056 0x10bc2ca8571023d 0x1e9408c883b0b7a 0x20ee05987b314ea)))))) (q (q (q (q (q (w 0x11ba57bc5bd1195 0x12ec2af4af9871e 0xfb41bb83ee95f7 0x2bfe29e83ec95fb) (w 0x2d43d68afd002d 0x1172580c53d015a 0x2bbc21583551102 0x14f405680b507da)) (q (w 0x8fa440cb01064a 0x10bc3904b0184aa 0x2b0c3dd4b038f4a 0x2c0c2ca85b7160b) (w 0x1662440c8810f42 0x5c581c42b09ba 0x2b0c3d083ed08a6 0x2b405a87ad0b7a))) (q (q (w 0xfbc1bb845c960f 0x1eec56187a107da 0x1eec05680b5160e 0x249e49383e29587) (w 0x2204291856d1585 0x2b0e25d87689103 0x248a554c5b71551 0x245c5674b078966)) (q (w 0x1e0410b86cb0c46 0x46e134811b051e 0xc5618a84ad1505 0x155c2de85b708b9) (w 0xddc0548107062a 0x2d429e83ed07de 0x220408d87a1015a 0x1ecc53a883b0e02)))) (q (q (q (w 0xd3c1e7411b8166 0xbcc4134315879a 0x20ee0b3890a88bb 0x95c12a87690f02) (w 0x9c413685ae9103 0x954566878094eb 0x249e0798926959f 0xaa415384550f42)) (q (w 0x299440c4b09887a 0x10f458487bb0ac6 0x299610b82ab0552 0x1a34584c6370541) (w 0x155c25687a915ce 0x1eec29c85bb0416 0x1da43c0827d159e 0x2314567c25704aa))) (q (q (w 0x1ecc08d87a50f6e 0x25b42474b0b8166 0xa9c273883512db 0x26643d44b0d8556) (w 0x2c2c3dd8563161a 0x46c3db87a5159e 0x251a059c0b30f66 0xaac15384e712da)) (q (w 0x85c328411b8ac6 0x2b3e256892292db 0x155a585c42507a5 0x2c462dd8b0f8a72) (w 0x1c02589c4ad0f51 0x16c1f640b38166 0x10b42354b1587d2 0x41c12a855501ce))))) (q (q (q (q (w 0xbd400987a5021a 0x2c541f583b100a6 0x14f4003800f0f5a 0x46c3dd40e781f2) (w 0x1ea43d2843d08aa 0x39e3db80e7095a 0x4c18a80d30231 0x2c541f7840705ea)) (q (w 0x1c0407c80e70756 0x14f4059800f0f5a 0x46e17a83ea81cf 0x2c5e007842f0231) (w 0x14f453488810e01 0x2b9c34686c50f4a 0x12b43d484bb0ed2 0xeac58a40e781ce))) (q (q (w 0x158c5864b198a7a 0x1a3436288809637 0x1c0412b876915ce 0x2206073853d0aba) (w 0x12840bb837d0a01 0xec40094b1d894e 0x22b41f783eb06e2 0x14402c853d063a)) (q (w 0x271c58e83ea963f 0x14f417c84a700b2 0x241c16784869643 0x2c742d385569647) (w 0x129c250805907d6 0x22043d482f908ee 0x39e29e80b301ce 0x16bc2d3c4f90539)))) (q (q (q (w 0x29d408f840b0b56 0x16ec29d80b3001e 0x29d61ca86e09103 0x1c0c08c842d08e2) (w 0x16ec00787ad080e 0x572440c0b31102 0x1e92270c48709c2 0x292c18e48819102)) (q (w 0x2c9e12a8700964b 0x2b343c08b299332 0x1eec3d285bd0f6e 0x1eda440c881159e) (w 0x16f43dd8b1b9636 0x54c1204b2b8b76 0xe0c21e8466965b 0x2cc636288f4965f))) (q (q (w 0x2cce293847b0aad 0x2cd6359884914e6 0x19943ce84290231 0x1e94007840f0802) (w 0x9c41368a668ccb 0xdc408f845f036e 0x3c2358471080e 0x1ea43d28b2b0cca)) (q (w 0x290c2d7426d8f42 0x199629c845f8b56 0x1464521c92d0d19 0xa9c2738b0d092e) (w 0x2ca24bc1670556 0x39e44080e704da 0x1572136c2c30905 0x2dc11648818976))))))) (q (q (q (q (q (q (w 0x2c3628c8ab494cf 0x102e2b8840b0239 0xeac59bc0d31155 0xaa431581069673) (w 0x101c08c4b3b854a 0x2b2e10b8aca8233 0x2cf620484010799 0x1c0259fc269022d)) (q (w 0x474149840910ca 0x16542c8826903b6 0x2c1208ec4270816 0x3c08e840b8b72) (w 0x2cfa08ec7a50166 0x22245824b3f801e 0x1e943ce8a01167e 0x39c3d980b3023a))) (q (q (w 0x20a44eb83da823b 0xaa4153854b0d5a 0x1e9408e842f0f4a 0x1e9420580e70f66) (w 0x148c2968b14823b 0x9a41388aee8817 0x46408f8013085e 0x3c3d6840708a6)) (q (w 0x4c53a846884e3 0xfac17a87ad162e 0x27d458a4a0181f2 0x1c041388a010812) (w 0x1ecc059811d0f42 0x1e0208ec7a501ce 0xfac532811901a2 0x3c07c82ef020e)))) (q (q (q (w 0x2acc426411980da 0x1c0408c8ad684e3 0x1e9408e87b30f6e 0x2b1208cc0b301ce) (w 0x3e43d0854b1346 0x1e6c55d49a381d2 0x1e7406c80d30f02 0x177c0838b3b016e)) (q (w 0x1924571854b0d72 0x1c044d1854b0d6e 0x4743db81190f32 0x2ce05980e70f66) (w 0xc62073c39108d1 0x2ab208cc3910582 0x2bcc35c411d89ce 0x36455049a38a96))) (q (q (w 0xfc4441801293eb 0x28061d783cc9107 0x26d2532c8531031 0x46a4dac7ad0026) (w 0x464441411b81f2 0x46603680f905de 0x2352441c1dd09c5 0x11dc2434ac5875e)) (q (w 0x230622788c095af 0x1e7415282a90c55 0x113c22989b48c57 0x10f41ed87a115c7) (w 0xa9c3708ad108d2 0x21c3704ad18552 0x103c390812915a2 0x21d44148649149e))))) (q (q (q (q (w 0x152c35786ad0d6e 0x2b42315c62b0166 0x34c1e9812906a6 0x1ab441484290166) (w 0x18ac2a586b70c92 0x15cc206462b8e02 0x18ac3904a4f88a2 0x2b4603a8a5a8c57)) (q (w 0xd341e5852d0b21 0x2b343db4b058692 0x2c5e2dd85bd0f76 0x24a259dc4bb0aad) (w 0x95c380492984fe 0x18ac49187b2967f 0x125e24b87689683 0x18ac3d9855f167e))) (q (q (w 0x125a59fcb410f52 0x1eea24bc78104a6 0x1ecc2ab8b3f0a72 0x242c3c04b3f8c56) (w 0x59c573868d0d8a 0x18ac3d988c5164e 0x1ecc59f87bb1586 0x12ec3d94ac38c56)) (q (w 0x1da2573cb3f0c56 0x1a343628ae71076 0xa9c56184e7091e 0x18ac3d984970556) (w 0x29c423744979586 0x245c24b889b0f42 0x2b0c273848f0d16 0x1ecc15582a9054e)))) (q (q (q (w 0x1ecc59f8b130c56 0xa9c49344978c56 0x138a493c43d0552 0x2407d4a7183b6) (w 0x2c6c59487a89587 0x16f458b87bb0f02 0x18ac3d984970b76 0x2b9e10582a0892f)) (q (w 0xec458a4b1384e6 0x1c8620e8720964f 0x1e043d484ad12c5 0x1ecc2358b171656) (w 0x1c0638087210c56 0x1b864da838f0dc1 0x1032380c4970e02 0x2cc29185270e42))) (q (q (w 0x2ce24b86e10e02 0x1ea4370c53b1571 0x9341248167042a 0x3cc1f1866f0d8a) (w 0x1e844da8403080a 0x2cc21e8ae306e2 0x18ac3d982a9054e 0x249c3c04403892e)) (q (w 0x12d42ae470184a6 0x2c6c12987a90e43 0x16f458b87bb0f02 0x18ac3d98b3b0b76) (w 0x2952493c4030ed2 0xc04247868b0c92 0x1eec27382ab054e 0x1e6429d87a90a72)))))) (q (q (q (q (q (w 0x2cc231870110ce 0x1da4493853d0f42 0xe0c31587b30806 0x2ce24b8a75092e) (w 0x1442201c2571135 0x9f411544978416 0x1a2e31782a08c57 0x1c064b78b1f1479)) (q (w 0x21ea493c6c51459 0x14f438049b58766 0x11dc380c4b305da 0x29560748248945b) (w 0x235253ac0d3114d 0xbf41f44ab98756 0x2c5e1d5894c95c7 0x1e9258dc0d9114d))) (q (q (w 0x57c0c340b38166 0x2ca61d883ec963f 0x432562c0c71589 0x13542894b2b80da) (w 0x11241ed4b3f8b2e 0x2d0e2db855a9683 0x213a5a2c4270795 0x2d262138b478b72)) (q (w 0x16625a5c0d90481 0x214c24f4b4d84ce 0x2d4621e8468969f 0x9025a7c563169d) (w 0x5725a9c153018a 0x5c32b41d783ae 0x2d563ec8013001a 0x2d5e06280d50cad)))) (q (q (q (w 0xfac1f682f91489 0x33c32b4a458a86 0x21c0944b598186 0x7bc2804b5b885a) (w 0x54c110823c96bb 0x2b661d08ad896bf 0xc8a5b0c53f0941 0x5725b1c34507ee)) (q (w 0x2dc5964b658076 0x6fc4868a2496cf 0x2e405d85d0944b 0x4c00b868096d3) (w 0x23025b5c711001a 0x4a460c41b0762 0x9225b6c38b0722 0x99c0df4b6f908a))) (q (q (w 0x2dc62ca859103b6 0x160c01185d116c5 0x2dce1158585045a 0x296235ec6bd0459) (w 0xafa52cc5410762 0x72c2c342bf884a 0x7e41bf84fe96eb 0xa045ba822a96ef)) (q (w 0xa525bac82f115e 0xf7a5bcc1ad036e 0x1b14414824b0096 0x2dee07a86b90d5a) (w 0x186e123861b11ed 0x82c249868311ed 0x4dc256875305ae 0x4e431546838276))))) (q (q (q (q (w 0x245c40d462b826a 0x21340798b7d8c46 0x186e105861a96ff 0x18ac3af85bd0e9d) (w 0x2e0e25c87429703 0x12424bcc9790925 0x11fc4db4b8589ce 0x153c3ad4b879696)) (q (w 0x152450e84909713 0x2e2e5598246943b 0x226a5c6c139026e 0x2e343ad8b8f8b7a) (w 0x2e365c6875a9723 0x2e465c88b9384aa 0x2c6a47bc20b11ed 0x4dc5c24b95884e))) (q (q (w 0x1d4c521813b8276 0x29a4462853b0ec6 0x9025c2c139026e 0x2cc435c4b978a6a) (w 0x2cc609c81370a9a 0x2e143ad8b910e96 0xf725c2c6f91726 0x55c49c49199232)) (q (w 0x2e165c2874e9723 0x28425c9c2730b2d 0xd0c1834a1188ee 0x4e409b861a9733) (w 0x27564ea84908c37 0x226a5cdc2551331 0x186c39b4b9d84aa 0x187c2cf461b84a6)))) (q (q (q (w 0x2a6e26a8a9a973f 0x1d8a5d0c351059d 0x12b43a9813b118a 0x14e42dd85588277) (w 0x139c34f87528ab3 0x15643b185630b3e 0x1b1434486d50276 0x2e143af8aaf0c42)) (q (w 0x4dc47a413b8c36 0x14a45a5461b8272 0x4ec3a7469f8aba 0x1d3e36685a08277) (w 0xbea09dc13b1719 0x1d6a3b1c4a306f2 0x22bc315475b9662 0x186a315c13b0e76))) (q (q (w 0x254a315c62b0c3a 0x4dc256875305ae 0x2e0c3ad83a10272 0x17d23a9c55f0eb6) (w 0x178639b88f70bc2 0x1be43ad813704ae 0x1d6c3a9813b0e76 0x1a0e34187428ea7)) (q (w 0x21cc09d8b810e75 0x1d0e09d873b026e 0x16523a9c75b0ea6 0x10d438c475b885e) (w 0x22bc11582730b2a 0x4dc29182470c3a 0x4ec39d81350272 0x18ac3af87530e8e))))))))) (q (q (q (q (q (q (q (q (w 0x12ec09ac7430aae 0x4d425c86828273 0x8aa09ac1390e6e 0x1fc08341399146) (w 0x1ab409a8b888c57 0x11c209ac61b105a 0x15a4328437186e2 0x1a0e168831a8c37)) (q (w 0x4dc37c84030bc1 0x4d43a5813b0e76 0x115423541358e86 0x4ee039810e826f) (w 0x242a201c0f71369 0xec16745e19566 0x1c661d586b28df3 0xf3209ac1351719))) (q (q (w 0xaac23a47378852 0x18a6155862888eb 0x18e2325c2ab0c95 0xd5c44142ab8556) (w 0x1cee1d58afe8c73 0x2d0a3a1c0d916ad 0xd2c58247478a72 0x1d4e2628b628e97)) (q (w 0x1a7a3afc25116a5 0x3c541469f84aa 0x228e2b689e89107 0x1e8a354c32f0d51) (w 0x131434747a381b2 0x23d62a089e08d1f 0x285a1b3c44506cd 0x149425448f78a7e)))) (q (q (q (w 0x88c3af44a5894a 0x1d7e2db88a28953 0xd9a19dc4130675 0x14b454a4367870a) (w 0x10d42ca8599141a 0x28a2451c0df051e 0x16e44784953802e 0x149c2948b86936b)) (q (w 0x91a4f0c2550ab6 0x23e424849e984c2 0x123a0f1c1e311f3 0x146c45c4a1785ae) (w 0x28a616b83de9173 0xfca51bc0e1146d 0xf02541c5410762 0x20bc43a84130cc2))) (q (q (w 0x2a560f384f48cc3 0x4d42e385e30179 0x2abe06a8a78817b 0x2bfe07b80c50211) (w 0x233a582c6390079 0x25c2598c0f30892 0x25c629f84ab099e 0x23c21b8c37108d5)) (q (w 0x3d405e4b438b6e 0xae43de4b5381da 0x15fc26b83c3078e 0x10bc2cb4b57826a) (w 0x150422a83f296c7 0x7840f385109703 0x2a8e28b8aa283c3 0x28d610b8a350541))))) (q (q (q (q (w 0x2e0e02c805d07d5 0x2e16027805307d5 0x2e1e2a182ed12e9 0x2e262b4843f0b39) (w 0x22625c6cb0d0b3d 0x2e8e09a843f088a 0x24a41048b090d8d 0xe541c7800c9613)) (q (w 0x5a609a8168974b 0x1ef22e3c1350b8d 0x4d42e847bd826a 0x172e09a85ca8ba3) (w 0x1822002c1350009 0x4d43054609826a 0x181609a86048c17 0x17722e7c1350b9d))) (q (q (w 0x4d444c45dd826a 0x7fe09a81fe9133 0x2a3a0d5c1350355 0x4d435e4a8f826a) (w 0x2dce09a8b728d7b 0x1ed209ac13516d1 0x5ba5b4c0c3019e 0x28422f9c0050be6)) (q (w 0x3c41ee4a11895e 0x2ea6293894c974f 0x17aa5d5c1350645 0x2d0a5d6c14b000a) (w 0x14ec4014b438a72 0x4c3494baf8a72 0x2ec63f98017001a 0x12425d9c5d10645)))) (q (q (q (w 0x1b1445f824b0a3a 0x15340b386b90d5a 0x13cc5cf890a976b 0x14cc4d54b9f82d6) (w 0x7740ed812e976f 0x24be09f892e9773 0x2eee07c8b85020d 0x3e45c18b8500bd)) (q (w 0x180c338841480bf 0x291417e83ea882b 0x8b40118bac9707 0xd7c2864bad8456) (w 0x1ab442984ed0b3a 0xa4a2cec6b50cba 0x129a5dec1ad036e 0x2efe2a1817505f2))) (q (q (w 0x11a25e0c0a30179 0x2eca5e1c355069a 0xe40874bc5856e 0xf4a5e3c2cf0062) (w 0x1b3a5e4c2c501ae 0x59c2cf81830bf2 0x49a5e5c56309ce 0x18b403d80ad0116)) (q (w 0x238c545810f0212 0x6cc05b87110e5e 0x1be42424bcd8656 0x1344266832b0906) (w 0x1334257826c8df3 0x134c2c9426d89a2 0x14c17d4593899a 0x2f4605b8890979f)))))) (q (q (q (q (q (w 0xb8e327864305c5 0x193a5e9c0d10e5d 0x3cc4d24bd58c52 0x2f66260848297af) (w 0x61a5edc0f30c25 0x43a4efc54d13be 0x20ea5eec10d014e 0x158c41a4bdf8d8a)) (q (w 0x25de0a2897697c3 0x6225f1c167030d 0x3e431645518aa2 0x8145b58bdd021a) (w 0xcd4198832b117a 0xb1c3ec8bcd00c2 0x12342a284c10586 0x89c29b48bd856a))) (q (q (w 0x2f1c06c83c9179b 0x154c388810f17ba 0x122445e88070972 0x61c0a28061090a) (w 0xcac0de84d30306 0x22f63bc84d1099a 0x2b8a5f2c53d14fd 0x2f9e29e8b190756)) (q (w 0x150421e8a890fcd 0x133c26985ad0b62 0x2fa626c88989513 0x1ff25f5c51d142d) (w 0x214c5984bed895a 0x152c3568b319052 0x25de4bb830a97df 0x2fc64058ae90e5d)))) (q (q (q (w 0x2d962428b650905 0x2fce26884cd0366 0x2fd606280d50c59 0x90a5fbc0591225) (w 0x30c1574bf984e6 0x16425fdc107019e 0x243a5fec4cd09a6 0x24d2487c4d1099a)) (q (w 0x1ae435686c510a6 0x2ffe1d58b44926b 0x300621383ab1579 0x134c139827d17e1) (w 0x5144814bf1899a 0x134c22a85b49807 0x7f41504c05899e 0x9040688298980f))) (q (q (w 0x1ec18e4c09847a 0x86410d81689817 0x281e5038246981b 0x22fc35c86c502ce) (w 0xb5c5484c0f8d5a 0xb7c07a89a09523 0x30460be82109343 0x1602609c5e90c09)) (q (w 0x301a60ac5650822 0x9f43a04c0784fa 0x3066294823c982f 0x26b2559cab30499) (w 0x1334269827304fa 0x1a5e3058696935b 0x226260dc05d05f9 0x82c3454c1d89d6))))) (q (q (q (q (w 0x95c3884c1f905a 0x2fcc12a87109843 0x158c2c14c219842 0x3086610855e9847) (w 0x1fca612c0d9047d 0x1de2613cc210b7a 0x28c5d64c298416 0x85c41d822d0492)) (q (w 0x9f4485892902da 0x1b542ef86c50ac6 0x30ae5f086cd105e 0x243e150890f1851) (w 0x14a41398bd31601 0x14ec3fe8c2b0f22 0x202c3f985bb101e 0x243c3d68c21184e))) (q (q (w 0x1b5431b8c2b0f22 0x1eb429d87fd17c2 0x30843f985bb101e 0x2fca487cc271016) (w 0x1c44487896312aa 0x2fce03c86ee921f 0x308648784bb0ef1 0x251a371c8450dc5)) (q (w 0x23143f9484591da 0x309e13982a091db 0x1b3c28d8687142d 0xb5c2738947108a) (w 0x158c3fe8449108b 0xa8413988bc9853 0x18dc2ff817d02ce 0x308410589470daa)))) (q (q (q (w 0x156c48784ad0ffa 0x1fcc534880b0ac6 0x122245ec8ed101e 0xcac5e58145178e) (w 0x2f9c10584d1099a 0x308419888bd087a 0x1ff425c88ed101e 0x29a4405890f095a)) (q (w 0x1f9a45ec7f30e22 0x29a440588bd1852 0x12b4476880f0fe6 0x22f648784b90f92) (w 0x202c31b8c270b25 0xb5c24a89870d1a 0x154c29e87e702ce 0x1ff43e484e7117a))) (q (q (w 0x23b440784ad0972 0x164e610820b121e 0x18bc416883b17d9 0x1b2415048bd8542) (w 0xbf24c3cbe111db 0x82c45e4bc780ae 0x9543bc8791135a 0x164c2aa871104ae)) (q (w 0x5142444593921e 0x243e01b815c917b 0x28824d6c21d048d 0x5a42494bcb8822) (w 0x10fc222864e82d3 0xd7455183da97cf 0x134c1478b6286bb 0x14145564aa3899a))))))) (q (q (q (q (q (q (w 0x30861cb846897db 0x1814614c1650b95 0xf0428b859e985b 0x28462a18a10985f) (w 0x3012618c63715cd 0x59c3fe4c058a82 0x15941fb85809867 0x2ff62138bfc986b)) (q (w 0x251a61bcb630e5d 0x85429b4c398ac6 0xeac4ac80e90492 0x301261dc4d109a6) (w 0x30160dc81bd053a 0x9fc61ec2090541 0x13442668488987f 0x310e02585d09883))) (q (q (w 0x144a622c5dd0bdd 0xd8c1834c47867a 0x31140b74c4986be 0x312e3368834988b) (w 0x21044e64c4d89ce 0x202c551872e989f 0x2d3e5a786ac9547 0x164c4038aa30a92)) (q (w 0x314e1d0866098a3 0x30ec0378bfb0875 0x291417682f90736 0x1ff4235846f0a86) (w 0xcac3ac8be10b7e 0x15e42cd83350662 0x206421e83eb0b26 0x214c62887e70e22)))) (q (q (q (w 0x152435c86c50d5a 0xcd65518593100e 0x172c302827f1611 0x158c3d684c302ca) (w 0x79c124821f043a 0x18b400d80e9049a 0x2c2638880f901ee 0x2c243bc82510275)) (q (w 0x3e407b8bf50c5a 0x167c35c86c5066a 0x152435688530ac6 0x1f9c2c988071546) (w 0x1c4209dc71118a2 0xb3c620433597a6 0x2c261398c369547 0x201a5e9c031021d))) (q (q (w 0x4ec3c8859304e2 0x2fcc0834bf58fe6 0x3a43888741016e 0x152435c86c50492) (w 0x2c2410b8593100e 0x2fce2f7816e9613 0x1e4426684d31611 0x2fc45514b098276)) (q (w 0x5742a184ab05da 0x82c4cb87fd0542 0x2c243bc825b1076 0x134419584cf0366) (w 0x242c0af87110c6e 0x1ae4362824901d2 0x85c2c988070a92 0x2fd43f3813b0f22))))) (q (q (q (q (w 0x1052195c7f31016 0xfdc3a98047026a 0x1d04124859f06d2 0xd1410b890b1032) (w 0x158c13e85831242 0x1b1441788530656 0x152435c86af0d5a 0x4ec3c887ad0986)) (q (w 0x4ee2c988070fe6 0x61a195c0dd1295 0x1de40af80610416 0x1eb614e8a888987) (w 0x1be62c984c10df1 0x1ac03984a90c59 0x20a43d6462d8e22 0x2ff43ec854d0d5a))) (q (q (w 0x201c0de81b90b72 0x1ec37747ad8b26 0x2f3c4b846ef8e22 0x6f43ac81b30df2) (w 0xee41ea84d10662 0x152435c85ff0986 0x41c3778593100e 0x61237cc3350e22)) (q (w 0x1ff40b382d712ee 0x1bbc3e48bcf0956 0x13442668331099e 0x612266c06107aa) (w 0x10a40b3829913ca 0x14a429f83cd0ffa 0x18426184cd0a4e 0x17fc19a81bd0366)))) (q (q (q (w 0x152435b86490d72 0x1de42c988070f5a 0x1c4437c81070fb2 0x12ac61941b3866a) (w 0x134c2da8179049a 0x3a43bc84d1099e 0x1ff40b3824c837b 0x10f416881bd0a7e)) (q (w 0x4ec40789a515b2 0x201c2a486b90d8a 0x6f607487790b26 0x12ac02d826d05f5) (w 0x9b62688331099e 0x1ff4198c16712f9 0x1cba136c3d504da 0x9b429383cd0852))) (q (q (w 0x6cc0de87d917ee 0x1b1419a81b90ef2 0x164c40385490d72 0x6ce3f9813b101e) (w 0x6cc128862d021d 0x1e420d9c711066a 0x164c40381b304e2 0x6e645b82a08367)) (q (w 0x203c0d98c050fcd 0x124209dc7f30276 0x3d42e541b38a2a 0x9b65758604837b) (w 0x42a19ac16d1341 0x5fc11544c381ae 0x1b142ef82a11216 0x85c52a417f8c6e)))))) (q (q (q (q (q (w 0x133e15c83c6899b 0x172a268c1cd0a25 0xd7c28844d38176 0x16e42ed459386d2) (w 0x200457688028c5b 0x291a377c7ef0e5a 0xd9622283db06ca 0x18363068673082d)) (q (w 0x4ba37cc5651339 0x12c0c24711885a 0x1d662b385828e5f 0x1de626284cb14c1) (w 0x11142b18c530645 0x16e45764791887e 0x1c2c38b86f70e2a 0x1b433b47ad8dfe))) (q (q (w 0xae41698bb28f93 0x1f9e10588a08fb3 0x622131c2630d49 0x1a923f9c01d0046) (w 0x168a3fec4cb0992 0x51c418480789de 0x1744325480b842e 0x18fc16982ba901f)) (q (w 0x105c33886730c06 0xb5c5ea42bb8682 0x1044327441785a6 0x10bc392463f8826) (w 0x4c430046718f86 0x19ce28c85808c03 0x1cba418c56f13dd 0x11607883df008a)))) (q (q (q (w 0x1cbe3068345188d 0x12240ebc03303ad 0x164c1fb872e92ef 0x3c607883de8e5f) (w 0x3c24d0c061030d 0x1f6417140f185b2 0x1b2c1ef8167043e 0xe84079844712fa)) (q (w 0x1b144be81650fce 0x197435688290d72 0xf141a083f90d6a 0x1abc43a83a10786) (w 0x13e44da42e38a9a 0x3b44c147d98a7e 0xb8e05982e29307 0x2cc10587f30179))) (q (q (w 0x1b144be898302ca 0xb8c2a686b90bfe 0x269626f815c85c7 0xb8a4f2c20b0a25) (w 0x6fa171cbd704e2 0x4ec2e941bf8276 0x243609d890c8ba7 0x23f2498c13b1261)) (q (w 0x4ec47f48fd8276 0x3609d800c91ff 0x5a009c13b0025 0x4ec38140178276) (w 0x287e09d8a1e8e07 0x2dc208cc13b0231 0x4ec3804a898276 0x28b609d8a2c8e03))))) (q (q (q (q (w 0x2892551c13b16d9 0x4ec5d24a258276 0x254e09d895295b3 0x1a9209dc13b125d) (w 0x874131492f843a 0x2bae0e5814c84c7 0x1a82497c567125d 0x5c33b4aed801a)) (q (w 0x5c009867e9613 0x85c5bd4b6d801a 0x5c0098aec96e3 0x2dd65ba8bac95db) (w 0x2dee00680170ca5 0x2cb429482210e91 0x2e9610e860a965b 0x2dc405c821716e9))) (q (q (w 0x20c01e4b7184fa 0x2f3e13e858696eb 0x9325eac5190455 0xf7c4c180bd0096) (w 0x310c1ef4b5396a6 0xc8c079897d1306 0x2d4a5f8c4470882 0x1ae436282290166)) (q (w 0xf0401286ad1052 0x1abc53683a110ea 0x12c456b4a6d8a8e 0x340098b0895af) (w 0x1ae42ef8b709613 0xe8435788750786 0x1b1405982e316a6 0x9435688290d72)))) (q (q (q (w 0xe8443a83c30782 0xa825a9c5470d5e 0x2dc61158bad0386 0x2fd613a827b0c11) (w 0x1b145a9884d0f29 0x29b653685470d72 0x1eb25a9cbd50b09 0x8a45368bd58af2)) (q (w 0x50409e824097ef 0x16e4465871c97fb 0xb8c3bf87730ada 0x26fc2c58488980b) (w 0x9440a98add165a 0x90410a86ca965b 0x1b14602825102a6 0xf0c05b854d0d72))) (q (q (w 0xe842a686af10ea 0x1bfa536cbf714da 0x153435c86c5109a 0x1a0c1ef4bf794da) (w 0x12f4315868381d2 0xadc5f84c0580fe 0xb8c3b38c050f0a 0x20a435c86c50166)) (q (w 0x9415a80b70d5a 0x1abc43a83c30782 0x2fdc1d08a6d0a9a 0x153435c86c5109a) (w 0x2fc603c810e94db 0x143a436c90d10d9 0x28240f382a10afe 0x25f461f821d1132)))))))) (q (q (q (q (q (q (q (w 0x18dc362865d0d96 0x3cc2a386b90d6a 0xfdc20980b3088e 0x2f5438a8a0994da) (w 0x3445f886ea97ef 0xb8c3b982510e56 0x54c56b4bf197ee 0x16e4454871c95af)) (q (w 0x103c171877d0ada 0x2cb43e648a994da 0x6c4af830f059e 0x12c05e80b7003a) (w 0x25f44c183c507be 0x1b1443a88290c92 0x1ae435786ad0d6e 0xce419e83410a9a))) (q (q (w 0x2cc1d083b90c1a 0x11aa025c25101e6 0x12c4544b2d8b72 0x2fdc2238bf11412) (w 0x12e53683f7087a 0xc8c61f81e11749 0xe0c223897d0d96 0x18dc362865d08d2)) (q (w 0x1e2c2a686b90d6a 0xfdc207843d0826 0x22a6025878114da 0x21b25d2c04b0f15) (w 0xae41e2486d8b72 0x1e545968ba497e3 0x29b4207843d1152 0x33c349404b8096)))) (q (q (q (w 0x9c402548a98186 0x29b613887968097 0x2b725d2c04b0e2d 0x1cd45fbc28f01a2) (w 0x1dfc5048815174a 0x12c536804b05c6 0x282625e831a8097 0x62025c04b17ad)) (q (w 0x29b600680170026 0x1a9a5d2c079020d 0x1ac03c80730952 0x282603f8a0897af) (w 0x21b2602c4eb0a1d 0x2dea3ecc42f0fb2 0xae45e2486d8026 0x246e152891a96f7))) (q (q (w 0x186a5e2c4ef0b3d 0x2fbc025461b8c96 0x30ce277850e8097 0x186a19ec33d060d) (w 0x174615c8b7b0ba2 0x131c50b8ad70ff5 0xb8c02587770992 0x3444af461b856a)) (q (w 0x2d9e5b383c492bf 0xf7c1688a090e1d 0x186c3e382b51052 0x132c328821516ce) (w 0x1ddc35788750992 0x1ab445f83a105c6 0x3cc025878f0a8e 0x186c128870e8c37))))) (q (q (q (q (w 0x12c17187770f1e 0x132c1d08aca85c7 0x12e171804b0992 0x128a171c763094d) (w 0x21c4514461b904a 0x21c625d85588ec7 0x23aa504cb050915 0x1832475c3a101d2)) (q (w 0x16f43ad4acb8682 0x2a4e25a8a928eb7 0x1b0a582c14f1271 0xe543614b67883a) (w 0x1ac3da4c37871e 0x194430e824e9877 0xf7c514841702de 0x2f84314441781e2))) (q (q (w 0x199c48b86510da6 0x105e2b185f1082e 0x105c31f8445134d 0x105e20884130742) (w 0xb443ff817312e1 0x1d741d088571452 0x2f5c106819c8be3 0x93c0af81530de2)) (q (w 0x204c2f8866f0d8a 0x8540ef84170be3 0x26fc49882850516 0x3443e582450482) (w 0x54c3ae817d12be 0x138c24544178e62 0x2cc20b8712934f 0xaac5f944178096)))) (q (q (q (w 0x1a9412780f11452 0x1b1c35f86c51052 0x8542f885631242 0x1f2c12089bf03be) (w 0x34449882850516 0x1d740be83a112be 0x93e398827302a6 0x1c4c12789b115b9)) (q (w 0x93e079804b082e 0xa3c12280d10e25 0x204402581530e62 0xa3c4cd42ab8096) (w 0x17c626f81be882f 0xaaa49cc939037d 0x26f449c424f849e 0x69c0f588ff16be))) (q (q (w 0x1fc25e82ab8346 0x1ac33d493982a6 0x1cc03586769337 0x2d7e1a884e29363) (w 0x2d7a5ebc487090a 0x121c2428b5f83b6 0x12ec56e89bf17e7 0x2e842424add82a6)) (q (w 0x12ec4b18525090e 0x93c56e80d50772 0x14942e94add82a6 0x93c56e8af100fe) (w 0x914143874895bb 0x128a620c2410a52 0x311e2cf8c4389ca 0xaae0a988b30555)))))) (q (q (q (q (q (w 0x1cc03582b31645 0x12ec0a984a90556 0x22ce56e824f0772 0x22cc25f807f0555) (w 0x1c82459c24f15ba 0x2fcc12247218a76 0x2b760a984bb137e 0x121c24280391741)) (q (w 0x149429482410073 0x2e860a9855d1647 0x2fce12783b90976 0x314624282c114e1) (w 0xdac2928c19090e 0x124262ac153097e 0x2fa262bc4eb02d6 0x31545f94be989ae))) (q (q (w 0x16f44334c55849e 0xaac03e86d690cf 0x93c5f984bf18aa 0x10b400b424f9166) (w 0x21643cb48b3883a 0x93c3c9887117e7 0x93e127878b0096 0x315628983610a1d)) (q (w 0x316602582530e25 0x316262dc8591025 0x5f4025824f10de 0x317616788fc98b3) (w 0x5f4127886f0dfd 0x26d2127cc590096 0x2d9a62cc4f70a7e 0x115c3614b67885a)))) (q (q (q (w 0x2fac1244c5f88a2 0x19bc33586c50d12 0xbac0094beb9452 0x106c2158aec98c3) (w 0x319605b829a98c7 0x80c6194c67821e 0x258605b89609867 0x2dc2634c3910d85)) (q (w 0x22bc48b862f01e2 0x2e430e8623105a 0x85c1d0829b0d96 0x1b6e10b86da81e3) (w 0x31ae31b85df16e1 0x1ecc0be80f10f95 0x31b6025824f04fa 0x8b423a83350269))) (q (q (w 0x314c34489170c4e 0x10fc45787910ca2 0x18743108623088a 0xe842b182490f4e) (w 0x52a19ac21704fa 0x206c61f876b0bd6 0x22bc48b862f0456 0x1b2c30e8623105a)) (q (w 0x9f43d9817d0176 0x11d607482171022 0x204413e84130536 0x2f3c15a887c8f23) (w 0x1fc36d84d70d06 0x1e442e6871308ea 0x93c13e83a101d2 0x12c4088c6d097a))))) (q (q (q (q (w 0x9f4632862a88eb 0x204463684750e26 0x266223ac24f0096 0x3c43e745cd84ae) (w 0x9f40be88eb0f76 0x258414d4683849e 0x9f434188eb0e2e 0x192c2904683849e)) (q (w 0x3d463586db826a 0xe8405c82171856 0x1e462b180b304fa 0x1b1c36a86311255) (w 0x3b41168c6b115e 0x158c13e821701ea 0x30c4cd810c90fb 0x258612b8109019e))) (q (q (w 0x1a0c4d787350e2e 0x2052341c4750b76 0x16ec341899b90b2 0x12c3fa468388ea) (w 0x3c43e14c658d06 0x26bc3fc853915e2 0x1c2c127827d02fa 0x3c60598c650d06)) (q (w 0x68c0bdc1eb02f5 0x2bcc33741eb834e 0x3c434187f695e7 0x104c208889881e3) (w 0x205c28a836c8d07 0x1b0a1b6c84505ae 0x9f414d4c6588a2 0x31be416884c98db)))) (q (q (q (w 0x3c457dc25715f5 0x1e4419a4c7188ea 0x2cc127817d0e2e 0x1e4443e83348f23) (w 0x93c0be8c710e2e 0x3c459d43358166 0xcd619a84750a72 0x1c523c8caf310ad)) (q (w 0x11d4078833515f6 0xb7c16e8bb281e3 0x204c2dc87f485bb 0xcd602580f110b2) (w 0x52a23acb7d0d95 0x215e116822f04f6 0xf0c1ef80270575 0x21d448b822f078a))) (q (q (w 0x92430e8623115e 0x6fa15dc2170742 0xf0a43ec20f041a 0x17ea565c3c51596) (w 0x1f2a579c16d05be 0x1e42312c7f50c4a 0x10bc2354b3b85ae 0x1fd419a80f10e62)) (q (w 0xaea19ac43d0096 0xcd45bf42bb8882 0x21643fc4335849e 0xcd42db85bd16fb) (w 0xe1c3064c7181e2 0x191418383c118e7 0x139c1b646458cb6 0x31d614f851286db))))))) (q (q (q (q (q (q (w 0x1fe438b825714d1 0x231454987ee94d3 0x9cc14d4a9384ae 0x12d42ab4c778b2a) (w 0x2ebc5348a930e1a 0x2a4e57d871694d3 0x1c1263cc2171675 0x156c2ab8257097e)) (q (w 0x2a4c29c8b3b18f7 0xcd4078821714d2 0x3c6127885918e2 0x24ea534cc7115f5) (w 0x524405493b828a 0x2a4e07989189017 0x202a579c0f515e5 0x198c32d86c504c6))) (q (q (w 0x8b41178149101e 0x98e10b86630bbe 0x2c4232dc43d1525 0xdf42ed480b8972) (w 0x184a1bec56d0b5a 0x272a2d6c0f302ce 0xa945bd45db81e6 0x11d62248474854b)) (q (w 0x11d2309c1d502b9 0x59448c447581e6 0x85c23a480f81ea 0x120c4d2848688eb) (w 0x272e03687b4934b 0x2a4e163815b090d 0x128a638c059094d 0x11d437f4c7d89f2)))) (q (q (q (w 0x320630d84a698ff 0x1952641c00f1479 0x321600b800d0026 0x14fc0df813b18f9) (w 0x2416160890498fb 0x12124e5c0751395 0x1212643cb6503aa 0x5a20e7cb65039e)) (q (w 0x5a628e821b0432 0x1f3a10dc42f1111 0x13fc49f4c89960e 0x25c0f6821089ff) (w 0x145fa493f813e 0x17c62b885f09917 0x32362de85b70ff1 0x323e26e84370b21))) (q (q (w 0x200c23581670cb5 0x1cd46448217085e 0x1144642465b8ff2 0x19c4647837108d6) (w 0x155c25c87c30e4a 0xe8432d856d0a72 0x16dc587465b991a 0x1db43bf84b9161f)) (q (w 0x14ac5b2465b8cb6 0x11d432d4c898b22 0x20ec30f8a868cb7 0x324e19f868e9923) (w 0x3256018802f090d 0x1e5c29c8ac70f09 0x14744964c978cb6 0x24b62d189d50daa))))) (q (q (q (q (w 0x1d9c583878d02ce 0x325c58387830892 0x2fca4eac65b0f0a 0x196e32d89d50b6e) (w 0x24342ca85f10b31 0x8b40768c8a8be3 0xae410b85d901ea 0x199c2ef8875078a)) (q (w 0x1eec1d083db0cde 0x77c4eb82d7101a 0x1fe43b2842f0be2 0x176639a8acf1006) (w 0x19bc08385ff1341 0x10f448c83db01d2 0x10bc235821702ce 0x176405b87170e6a))) (q (q (w 0x200c3fc820b05ae 0x2f322eccacf0742 0x11e42288017076e 0x14e458883710e92) (w 0x1d6c144842f0b22 0x5a223cc56d191e 0xdf427f41698572 0x13fe5ef866e86fb)) (q (w 0x1fbc27f80f31451 0xf541dc84790742 0x13fc63c872c89ff 0x11e227fcacf0bb2) (w 0x1c743b983d50772 0x279223cc4ff0efe 0x23b441a44ff89aa 0x23b6224836c8bb3)))) (q (q (q (w 0x11d423c49198fde 0x268616789a488f3 0x16f43fc49d5800e 0xd9c5c48aca979b) (w 0x1a6c34c887510a6 0x208c3314bdf8742 0x51404f83c500c2 0x2d940e78085056a)) (q (w 0x13543758a9d090a 0x2f7c24b850f0706 0x1e9410585790742 0x1cac23b84ad0fe2) (w 0x21d449d8182839f 0x2d0433786670bfe 0x128425182d102be 0x12b423b81cf09ca))) (q (q (w 0x16f4646820b0a76 0x16f41d089190742 0x13b44c441cf991a 0x2d92411c38506ce) (w 0xe1c26a868f0382 0x246610584970a1e 0x15e448c8a230d31 0x246610588230166)) (q (w 0x19140c3806316f5 0xf6c33788290bfe 0x128425182d102be 0x15e41d0891909ca) (w 0x82c41180b30172 0x2c7c4b7464588ee 0xf6c24b82d10606 0x1b442ff86690cba)))))) (q (q (q (q (q (w 0x82c5c486d50d9e 0x128416888ee9233 0x19142b4891909ca 0x1fbc29d84ad08ee) (w 0x11243f883a106da 0x11e42de8c8d039e 0x73e23c85bd0ee6 0xc043c687450b59)) (q (w 0x16dc3b383a1159e 0x11e632d81cf0f2e 0x17c22d6c5b7159d 0x16f45674645885e) (w 0x24660e7878b11df 0x11e448c88ed0f19 0x73e1d0865b039e 0x31da23cc4e91839))) (q (q (w 0x1fd42dc856d085e 0x73c40987930e62 0x23b60a3822a8cb7 0x11ac1b8862518c9) (w 0x1cc43fa85b9085e 0x24da312c1cf1026 0x2da40834919819e 0xb1c4688106926f)) (q (w 0x11d431248d180ea 0x47a312c1cf0f26 0x10241db493b880e 0x15a43a74409816a) (w 0x98c1e28acb0ba2 0x85c40787a701da 0xe844118579091a 0x189432d84490416)))) (q (q (q (w 0x20143d987930ef6 0xdb43ff4263839e 0x18941d0844904c6 0x8b2131c1cf0cb6) (w 0x18c442988af1266 0x61a2e8c2a10c5e 0x85c308465b80c6 0x1cc410d87f48c23)) (q (w 0x1d3e13981cf1026 0x1ed2407c2f7094d 0x11d43a7482380ce 0x1b0a3a7c1cf0f26) (w 0x1f6422b8451191e 0x1cc43ae87f50b72 0x1f660e788130ada 0x18943ec8c790ffd))) (q (q (w 0x1822312c1cf0f26 0x14277822b028e 0x2e9c50785a31266 0x18c44148853115e) (w 0x82c22482a10c5e 0x1ecc3bd80bb0172 0x18943a783a1100a 0x51e0e7879304c6)) (q (w 0x2a0a131c0d316b1 0x9444af474f88b2 0xaa615487bc8fb3 0x28c205ec0b30179) (w 0x2cc5e047bd8a86 0x24e612889389267 0x2fa24afc25315b9 0xa9c16e4a23898a))))) (q (q (q (q (w 0xb762638478854f 0xd720f1c16b03c5 0x2284397435d86be 0x91421a8a9688f3) (w 0x157a397c28f01be 0x164429383cb08f6 0x16f42ad8523084e 0x2a0e2628b569463)) (q (w 0x25a629d84ad12d1 0x232256ec1cf0b5a 0x1f3c38b8255179a 0xc041ea85da9193) (w 0x200c3bf81671192 0x2b1c38245db8772 0x2b742ed85b70a72 0x9543a348c9839e))) (q (q (w 0x2b742ed88c9163f 0x23143f748c9839e 0x2f6a5a0c70d04aa 0xe845a0816705ae) (w 0x23143b94b418bb6 0x23245a086fd04aa 0x176e0e78add0bb6 0x176a464c4e71259)) (q (w 0x1945d945db90b2 0x2b761c7886c925b 0x1c2a5a0c7c701e1 0x2d025abc5db04ae) (w 0x14e463d4b41897e 0x95c5ab85bd0e2e 0x219c3fc4b578bb6 0x2d045ab88b10f9e)))) (q (q (q (w 0x1bfa433c4750bb6 0x5f42bc886710d2 0x24e438548678bb6 0x157c2de87c30ea2) (w 0x176c5a0886704a6 0x21a607885da90cf 0x1c3c40682571161 0x176c25d85db10d2)) (q (w 0x176c3f880f090d3 0x16f44ab8c7e9163 0x176c25d88691162 0x21a41298ba090d3) (w 0x176c43383010976 0x21dc58845db8772 0x112454348678e2e 0x2dfa30fc84d0c3e))) (q (q (w 0x15e43c980f30576 0xaee2ed87b3100a 0x32434c06d0639 0x316a43bc3910716) (w 0x28ac24948b18bb6 0x15b446587309273 0x22c43fa85b912af 0x13d215dc5db0576)) (q (w 0x115c53144f58d2e 0xbc40bb896e8d2f 0x2d0603781069163 0x11dc25684f714bd) (w 0x189458f870a96af 0x18965be87f50b36 0x16f457b85230aad 0xa3c506859908fa)))))))))) (q (q (q (q (q (w 0x2722506c5bd085e 0x216439a49c982ce 0x189415d80b7141a 0x5c1db42bb839e) (w 0x1d7c110841b0a6e 0x13e447f81bf1112 0x12b45ab8a5f1722 0x1bbc29c856d08ee)) (q (w 0x1bf438280f31392 0xee42bc83d50df6 0x16f4563859b0742 0x95446243b78a72) (w 0x18940e782bb076e 0xdf4133829c839f 0x1a245034267977a 0xaee337866b0d8a))) (q (q (w 0x73c0a389570c49 0x316a0a3c1cf18b6 0x73c31281470b72 0x73e0d98834828f) (w 0xede279892714a1 0x182a078c80d01e1 0x51a312c2090406 0x51e2ed8805066a)) (q (w 0xcd61888349059d 0x51a2edc2f1055d 0x2ec64541478096 0x6a413a8bac8ddf) (w 0x255e2de8556924f 0x239c4d2803714e5 0x281e23b84af0586 0x22ae06583af1155)))) (q (q (q (w 0x213a01bc03707a5 0x239a391c56d0e46 0x1222427c477095e 0x250a506c4dd0592) (w 0x1c9a52fc47702aa 0x2cfa57bc427085e 0x8b258fc273053e 0x9c43894b3f8432)) (q (w 0x9ec104861096b3 0x2d665ac86fe96f7 0x148c2958561188d 0x4c00b82ac96fb) (w 0x2e8616682c9066e 0x2fbc3c94ba787a6 0x2ef61d68ba09767 0xa4a1dac3b5002d))) (q (q (w 0x178c05f429384d2 0x1c2a2f1c0b30b8e 0x242a5accb5911de 0x11445d04bc182c2) (w 0x13541c189e4979b 0x2a3a5edc59108e2 0xe1c2d088210ad2 0x1b72547c853163e)) (q (w 0x9ec5474bdf8416 0x112424f82a10ac2 0x2e4c1504a8f90a6 0x222c5f787349727) (w 0x96c0be8b5901a6 0x41c0398c3a97d3 0x2fa435983af04e2 0x11a25f4cb5904b6))))) (q (q (q (q (w 0x9c43984bf38736 0x2fa40848c1d81a6 0x2ecc3cb4be996b2 0x4a5f4cbe91767) (w 0xf7261dc34906e6 0x21343118449122e 0x1acc1cf82711026 0x2fa40748b59183a)) (q (w 0x9c43fa4bb39766 0x2ece5d9878b17d3 0xcdc15882ad1689 0x19c02c8106983b) (w 0x2ee417b808b12de 0xd4c57486931762 0xf4c59e852d006a 0x4ac0978b371156))) (q (q (w 0x9cc39580d3086a 0x316c0798a3498b7 0x1e2c2e687730416 0x2ece5ac8bb311de) (w 0x1f6c0a382710f0d 0x1f4c47781471766 0x157a62dc1471766 0xf2a4f0c25513c2)) (q (w 0x2aea632c41f075a 0xf6a63bc273016e 0x20a45b74c798a36 0x153435c86ad0d8a) (w 0xcdc1d6853696df 0xf4a63dc1410286 0x6c414e4c7f88f6 0x146c49c4c8d835a)))) (q (q (q (w 0xf422fdc5fb0496 0xa4a1e8c489121e 0xeb45278865166e 0x12aa149c4271112) (w 0x5de27d817705ee 0x2d12444c3730941 0x148c4ab49398a5a 0x2cd62138b34992f)) (q (w 0x27662b789d918c9 0x2aac2ca847b1271 0xcdc158447b884e 0x165423d8c969273) (w 0x3cc5b7447b884e 0x316622b8c589557 0x3cc365851f1451 0x210c37188ce992f))) (q (w 0x158450946e381e6 0x211428b836c919f 0x82c13981b886db 0x233c4e948458ee6) (w 0x19743568853128e 0x8cf8d6a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1823994134176776196),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,85771705958532),(20,130868728892618215167950853),(27,990909029164556421),(28,8560307180278673342613),(34,103374078441400680801665031),(36,1612345298024325127),(37,8120885333),(42,13825794191),(47,8191322753158112985223),(89,67),(94,234198726703366148),(115,1013431976714674377),(120,1144007222541082709),(140,1013428127148482695),(141,999917328669024391),(142,69827377963111),(154,15089819494550180372486),(155,1153061707440685271),(156,544968543817842724),(157,1040433780048076967),(163,16979255381),(165,1315075283132653572),(166,1315079681447600132),(174,810742502202318980),(180,3991977687376090651550908780716884230396018729),(183,10847144907794660253702),(187,9076838540037728886919),(188,105014636109975),(189,126455716831366),(191,1950091627557437481),(213,37480611392548597437677612),(217,1612356293946564646),(220,8120664112),(222,14647106643978392584196),(223,102266259734690),(231,14094924830807067254822),(235,98967322140813),(240,202315508604967),(241,1612459097813557295),(242,170427658133519),(244,15680227885003563122702),(245,70126183868677649702387846),(255,1819512527466668073),(258,981902380337037398),(269,1148557008301424797),(275,102266662445202),(295,761166616981053492),(305,707149264137011284),(306,15385134029617613914138),(307,633902378470275646620127625372),(310,32038674249289998237212676),(311,12081062043),(312,8120885301),(321,1612345298024710185),(326,9445872477612233072813),(329,77078356066364233897836697),(331,138551150149788),(333,47832782774292),(337,80273342496835),(338,262470492295739760873408970758),(339,262474421489161483201370275844),(340,32039670540121858879045636),(341,9335097437577800917128),(342,887298196832829572),(343,896305396087570564),(344,950348591616016516),(345,124804368744580),(349,188573156950054),(350,1459212463857246212),(351,1013427028241260745),(359,954875284611965060),(362,1612345298024783945),(366,33551491928950896100589612),(368,12027664488512367419431),(369,609136625549358436973267959942),(370,12027736550504854511622),(381,963883583378350214),(382,1035941177416278150),(383,1035945575865442438),(394,117112082899092),(401,15053020595190753755202),(403,923326993851793540),(405,120960574529669),(406,932334193106534532),(408,170431215231017),(409,986377388634980484),(410,954878033323925636),(411,119860593524899),(413,14021056788617746849869),(414,12101482989454908506180),(430,14094852773211485642831),(434,115465033918169381509677135),(435,1860056470931497033),(437,1121531560635859113),(438,572013783833829449),(440,140752589652175),(446,77380661434359820144066734),(460,554659404659050865896937603208),(474,75566055071188231870718099),(475,572013783833526319),(488,4787208281858330549579496553808040),(496,4464575988282216226838),(501,122060220711062),(504,1013428127551529110),(508,1531276106215890964),(513,1040449724912705683),(516,117661972979867),(517,138003609215111),(522,32039965719555534293139522),(523,9334881263145278742681),(558,1148544913002610895),(559,77380661420849021262217422),(570,69824827531317),(572,13577362136837067915312),(573,9445872513349314060476),(587,202317522141225),(589,1076488417469587590),(590,75264709141079201391853694),(591,210015244730455),(594,1071984270166769830),(596,99517144965267),(609,7859141721854412128389),(614,20804984885),(615,12544200348022356475909),(616,1657368647431487533),(617,119989023840511190087385094),(621,1639378441399271468),(624,586853704657659565798866616452),(625,138554371571884),(634,311994441502579288907440308268),(638,139654017630414),(639,202326044966953),(640,139654017433774),(641,1144045712428351662),(656,1945622115810689074),(680,544961945942654984),(684,1148554809748234424),(699,1144052860663316666),(713,202316515500080),(718,1697926886695206991),(722,572025879065714726),(723,1148549312122708154),(726,140204713124071),(728,1153061708313116862),(729,108313439240333),(739,1751936540138848260),(740,3481897),(741,1787965337157812228),(742,136904701190297),(743,1751958533056086060),(744,4685896366076104933396),(745,9298280533713791295624),(746,15385147558010427047996),(747,127556503052325),(748,572024229798051888),(749,8523301094991194112132),(750,1769972931565568044),(751,3547445),(752,8120606758),(753,378313914779222020),(754,3318037),(756,3252517),(758,3350821),(760,9445872497402972487837),(761,252559716987521837668862312452),(764,3449129),(765,3800421130838011592726),(766,22065479058408467467649032),(767,3547433),(768,15237560077027937501207),(769,14352044320389790793794),(770,1783483730447679532),(771,14499618272979467206722),(772,1819512527466643500),(773,1842030525603495980),(774,37480611536681379444654146),(776,32988905996308),(777,851279296895164548),(779,20804984870),(780,1333157302144147492),(781,628947897455209185316324098214),(783,69825901289525),(786,224857241894961),(787,14942340130748496445506),(788,26643054691),(789,905316444102901908),(790,9408979023552627589310),(795,3547457),(796,16913375373),(798,3252549),(799,119688268305299409180672066),(801,3252551),(802,9445872500151751557277),(803,3481929),(804,3514697),(805,27381252195),(806,80273342496875),(807,14610298737421724516418),(808,1878068121400131634),(809,756685010740740136),(810,900800198816596040),(811,954843394345042004),(813,10920801280799883444231),(814,3481969),(815,1013430876867518663),(816,15385147574503101579341),(818,77380661420850670529659086),(820,3449175),(822,1612356293946564678),(824,139103053611080),(825,1711436585126035507),(827,1134987379439861884),(828,1909596066832498726),(829,1143994578694602878),(830,963850593599782998),(831,1035908187637710950),(832,83572682702980),(833,2535563671855448907461402672087084),(835,3449191),(836,3481959),(837,27649343536),(839,37480722203628425615786028),(841,123155101302916),(843,1153061707440578761),(846,3088753),(847,9187523500931043066009),(848,810728206269186100),(850,1860053722890649650),(851,80274013601924),(852,113811198795911),(853,114855812081678866854158396),(856,1148541614467727510),(857,1139534415078768788),(861,138548934582325),(862,51177427936563469212387987540404125700),(864,136904768676024),(865,1117012568181407864),(866,3547447),(868,3137857),(869,20804460594),(877,71780786478922563354044984573366018054),(880,1126036811544150194),(881,8523595863),(887,2150145887743282344719585862893574),(892,563016480049553468),(896,9187519004480523280552),(897,1148541615004549255),(904,8301958174457539494028),(908,1139534415213011092),(912,136904701313193),(913,1153061709319733421),(919,1139527816062607517),(923,1013427028240867476),(925,1121518367436087446),(928,66524480446484),(929,815235655193903188),(930,8486403092793753395252),(931,140204713124024),(932,9445881522749001416890),(933,1153060607123661005),(935,1148538315932745878),(937,15053034108739421585474),(940,1711436585125773371),(941,9335178538108174434461),(943,1148557009912176828),(945,13245226163519336554518),(949,14942340133497879494722),(956,208915598762037),(961,1035926878865449012),(968,47834460635186),(973,98966516506685),(975,7859263343234412232836),(977,66498779207020608142491780),(979,572008835561725974),(981,9445872506201682968733),(982,83571340443700),(983,20805214230),(984,792713258406576209),(986,1116972980930379896),(988,9187325324955051303045),(990,70126220933327874010955926),(996,76169742915970285777748092),(1004,905323042246467737),(1011,24696938537),(1017,1333091880732368901),(1022,227056332455986),(1027,210015244501039),(1029,140204444491977),(1031,74357498236005668105797767),(1035,12618036868861838114889),(1036,210015244755038),(1037,1540282755446382614),(1038,779213455781740692),(1039,114860497212369227316109380),(1040,210015244501075),(1041,74959046177398833338679416),(1042,139654017376430),(1043,1148536116574019782),(1044,3383639),(1045,13209264929290070573078),(1046,3383607),(1047,3416445),(1048,9372085538152712339582),(1049,1071984270166614182),(1050,210015244730471),(1051,7859263343236157448361),(1052,1153061708313116883),(1053,170431214952489),(1054,8117549263472565567628),(1055,20804755478),(1056,227057674731542),(1057,188574767759382),(1058,123157987262585),(1059,138003474981012),(1060,9445872506202152935572),(1061,20804182038),(1062,20804460597),(1063,127007888842916),(1064,1148539965200285846),(1065,3383679),(1066,188022327492678),(1067,93098061247583763556368388),(1068,8523538517),(1069,968391031363379333),(1070,1148557009912430812),(1071,71334740735372763992096820),(1072,1153060609405583580),(1073,3137657),(1074,990909030104211609),(1075,9187491942194855477320),(1076,8560226109437932413063),(1077,3121473),(1078,981897982156013608),(1079,833250051756556328),(1080,1148554809278136489),(1081,20737073190),(1082,3416405),(1083,1013429776953188485),(1084,74357498236005668642955430),(1085,1040449725517078678),(1086,837766848812695697),(1087,7933005284632488460420),(1088,136905707946153),(1089,9187514494832574906515),(1090,9408852905719019782279),(1091,990909029164671124),(1092,74357498236005668240351430),(1093,833251703239147560),(1094,84122639433780),(1095,1112492474403037332),(1096,169328347742228),(1097,136905774579798),(1098,9297848145814540156980),(1099,9371635122109512581172),(1100,262470492037476332793191841836),(1101,140754200223928),(1102,9445633786827888050248),(1103,846777897163399315),(1104,24696938544),(1105,1153060607123431581),(1106,66524010545172),(1107,120960709206164),(1108,1008892638462648454),(1109,139102516387987),(1110,1044947826982305928),(1111,3416373),(1112,1121523314298577031),(1113,1013431426018943123),(1114,3449209),(1115,2629753),(1116,544989986912116756),(1117,1013430876867518665),(1118,129757540286501),(1119,3383655),(1120,1139534415481462938),(1121,1531270607113969684),(1122,140204444491960),(1123,1153060607928959133),(1124,69825901346854),(1125,9445872513899069612189),(1126,2793593),(1127,933484170208675426582076833840),(1128,8560307174228205158533),(1129,3121529),(1130,117112082866324),(1131,905307647808536721),(1132,127558516768877),(1133,117112082432133),(1134,4686035995257209241638),(1135,1044959372391325892),(1136,127558517137613),(1137,905324690708570245),(1138,9408947487359716966578),(1139,1044959372659728548),(1140,1333156202632519718),(1141,680113371110629461),(1142,11363464594523139973161),(1143,139104932913377),(1144,9445881522749001547998),(1145,572024229193990182),(1146,77380661434351023514378446),(1147,631425591586668718407550746814),(1148,1612459098283761702),(1149,95668719894569),(1150,1135034664614461636),(1151,1139514621721690274),(1152,1724948484660625468),(1153,169328817643556),(1154,1139538264241840329),(1155,1139538264241840292),(1156,9335160511064274591891),(1157,20804182054),(1158,1139514621251829917),(1159,810742502202318997),(1160,136904701452472),(1161,95668787273862),(1162,109413085282471),(1163,3514711),(1164,8117414155484079988869),(1165,32039854985043498058162180),(1166,1711437685778645084),(1167,9335160511064878760114),(1168,1711437685778513980),(1169,140754200363239),(1170,124804368728071),(1171,762591013652772409687696097286),(1172,208915598884909),(1173,115466436739914813580197948),(1174,17614096554156082378927494518110494726),(1175,1860055372158091323),(1176,851279847053607069),(1177,234199826416320516),(1178,207266465431590),(1179,74959193782879369118662776),(1180,65894242622850078675615876),(1181,122608030015634),(1182,12545182136590219395092),(1183,7674620246167789863048),(1184,170427859386390),(1185,1044959372659425413),(1186,1540278906014556182),(1187,1720444884832018526),(1188,170434436153382),(1189,120960574455941),(1190,120960574963913),(1191,7674552683927042113669),(1192,1049455825259896980),(1193,981897982156251301),(1194,1121531562716111001),(1195,1139547611433074913),(1196,1108007568553975958),(1197,1013427028039884957),(1198,1135011022027194523),(1199,1135044007443112084),(1200,76775976785272318907826302),(1201,1121531562716209305),(1202,828761849185075333),(1203,202326045212720),(1204,1144051210053394558),(1205,118211795779732),(1206,1878068121400131637),(1207,136904701427878),(1208,631419243840446821342454792354),(1209,9076811512392852299974),(1210,1108009218089869510),(1211,8707881124070914588813),(1212,31133455808773400576704534),(1213,38387195193903562189226006),(1214,20804460582),(1215,8117414164280978415764),(1216,1612345297018077222),(1217,20804460563),(1218,4058770141607283261478),(1219,572025879065493552),(1220,226506777952304),(1221,210015244755031),(1222,13577299074346180280329),(1223,576944441355342959913741787284),(1224,1153045214564933789),(1225,1153045214363574429),(1226,1144052858179518559),(1227,101165338640517),(1228,16711999672),(1229,1144052852139417685),(1230,563017031751532604),(1231,572025880273715260),(1232,5132024102214232180264296217116804),(1233,8120885298),(1234,76473118397796776538341508),(1235,9298203960426504749220),(1236,69827377963102),(1237,124257968619629),(1238,20804231206),(1239,69827377684565),(1240,9297920205609078169724),(1241,9076843046387410083975),(1242,9408979023553500029150),(1243,959382182505652377),(1244,1108016365720617126),(1245,5030646720144626139966433471561894),(1246,1022420481855627428),(1247,1022418282630906004),(1248,8781690634858913120422),(1249,968391031027835033),(1250,1013430327111630998),(1251,1148541614467629206),(1252,3800421137436624887830),(1253,9150490368207477612664),(1254,3375225),(1255,8560329696077853819015),(1256,14362534021),(1257,1657394489109307440),(1258,5132024102214232180264296217116807),(1259,140752589652063),(1260,9445872504552885543125),(1261,210015244755054),(1262,138004548583588),(1263,544961945942671368),(1264,1153058408100176025),(1265,77078171589914098054824056),(1266,202317387923497),(1267,990910129817165981),(1268,170428396429350),(1269,1148536116574019785),(1270,20804755494),(1271,1144034165945630846),(1272,1531345375045763092),(1273,202326045212752),(1274,990909029500231833),(1275,208924121587772),(1276,208915598762076),(1277,208915598639163),(1278,9408965508355497582782),(1279,1720444884831576111),(1280,120960574455955),(1281,74960337607122626161082516),(1282,1720545490481061935),(1283,76473081499814376750088360),(1284,76170886807767536089759877),(1285,13208332681420103868489),(1286,1139534964834541732),(1287,210015244501051),(1288,130857387614409),(1290,108312969494662),(1291,13208364209366475923529),(1292,118207567093831),(1293,210015244632123),(1294,544996034964373542),(1295,65894390187793823386845316),(1296,1531274456948449348),(1297,37782953658532082238308398),(1298,76473265944715673285705885),(1299,122060219670551),(1300,12618036865013211799574),(1301,2941239),(1302,1121523315238314152),(1303,1130504673687797908),(1304,1139547610023633080),(1305,117110136283270),(1306,32988905996310),(1307,7859209291242790887558),(1308,1040453574143320214),(1309,5132058759699407531524040141357188),(1310,74357498236005667501834374),(1311,1044949476249747589),(1312,959382182505652371),(1313,24092491814),(1314,8523395679379461947524),(1315,1720444885033402462),(1316,8117490733720443977873),(1317,139654017458350),(1318,77078245480485829779865774),(1319,9408852908469007302810),(1320,170431214927919),(1321,1612345298024800335),(1322,20804984882),(1323,1711498163213279324),(1324,140202431144134),(1325,936859236700323973),(1326,563016480049487932),(1327,1044962121438535813),(1328,1711436586065690677),(1329,1153045214564835529),(1330,227057674985566),(1331,1387190602873348146),(1332,9187239741164136095829),(1333,905324690440093841),(1334,119860593524892),(1335,905324692319182981),(1336,138554371571901),(1337,1139534415078654100),(1338,990910129816969369),(1339,127556503502957),(1340,828746454008995973),(1341,828748653367795845),(1342,63778253305456582278062212),(1343,136905708085432),(1344,124255820685381),(1345,56494725391956002173115378825762603014),(1346,50780529785106249844572200),(1347,210015244574814),(1348,77380587633858430155210914),(1349,101165338624135),(1350,135805256892580),(1351,4605604832314933125903707290935249642103152688),(1352,108211478892378172974243878),(1353,1044959371854258309),(1354,13503584176538181550119),(1355,626464158657640977000998150292),(1356,6198813158030546354216),(1357,127558852313197),(1358,136905037242564),(1359,1108003720128938134),(1360,120960574890132),(1361,1013429776953188487),(1362,120960574963781),(1363,120960709206212),(1364,1148557009912316094),(1365,8120942679),(1366,69827377963118),(1367,828761847507329157),(1368,544986138151632964),(1369,8120483862),(1370,8120582166),(1371,8120606742),(1372,118211795820692),(1373,169328817643540),(1374,120960574963845),(1375,1878051627853299780),(1376,7268863942938726662278),(1377,83573018247301),(1378,117111478493331),(1379,140754200477897),(1380,1139547610023706844),(1381,6896326306411165735022234807320596),(1382,69827377520693),(1383,17181909223),(1384,936859236700463237),(1385,10134429749),(1386,9076798001593969483829),(1387,127006747828393),(1388,1013429776952729733),(1389,9408884439714182586569),(1390,68010121075103512023670824),(1391,3539065),(1392,66498963782544987180384389),(1393,609136020754357694537387278470),(1394,1040449725517054102),(1395,21475328041),(1396,9335178530960543547549),(1397,1315111018065862660),(1398,981897982156111924),(1399,1139548159443837116),(1400,1121531560635736217),(1401,463918595878305799),(1402,8117414155484080029829),(1403,139103322218580),(1404,1153045214564835473),(1405,140754199847065),(1406,1108003719927685270),(1407,968375087102369939),(1408,9187325324955051303060),(1409,1153060607928934588),(1410,1139538264241578153),(1411,140754200355017),(1412,1135026966690889852),(1413,1013427027905642644),(1414,8255381526),(1415,140204713124072),(1416,140204444549345),(1417,21476384809),(1418,1108007568553951367),(1419,120960709206217),(1420,1121518367436087431),(1421,990910129817165977),(1422,628947897455209185317934907527),(1423,13577943186409672802365),(1424,75264192600716641195188359),(1425,74659729605326637284892836),(1426,76775608134141813517041800),(1427,1108007568822427783),(1428,1108007568822427798),(1429,905324690440110215),(1430,1148557008301703388),(1431,1153045214429700177),(1432,27717001303),(1433,1153058409711034565),(1434,9445872513349314060436),(1435,1139527817807241369),(1436,1139528917520195737),(1437,463918596079820850),(1438,120410818699412),(1439,1387141674538803220),(1440,689133216293068933),(1441,1148557009912447198),(1442,1139534415078768836),(1443,1148557009039925468),(1444,1148557009039925461),(1445,7859141737249454194841),(1446,9445872506202152755387),(1447,207266465685591),(1448,123709823778911),(1449,114859316620739711664037924),(1450,981901280825409620),(1451,140204444541135),(1452,1139537711398584407),(1453,8301958157414907936913),(1454,139654017433777),(1455,138554371514557),(1456,9408911461862038323398),(1457,9335178530961348853917),(1458,8707908162161353261224),(1459,9150598491985956544632),(1460,9150292209824074612856),(1461,119860593524888),(1462,1035947774888738918),(1463,66526762426390),(1464,6491133664182224201560955526725638),(1465,34714098371530974360876913147404806476809793323014),(1466,59243416400319521383055493),(1467,16040902799),(1468,138551150149807),(1469,3557138452),(1470,14094443003379419758719),(1471,51682885673013),(1472,9408852905719624155286),(1473,549710364806472495737670254724),(1474,122060220211335),(1475,1040455223679312073),(1476,1720444884026613847),(1477,8120582182),(1478,1720444884764966934),(1479,1139547610023649464),(1480,1139538264241643693),(1481,11807055755334630735920),(1482,9335065929424987136153),(1483,950360688592978068),(1484,12101555048698482335814),(1485,136904701288601),(1486,1153058408234393753),(1487,572024229797994543),(1488,119861063303365),(1489,2576128491667288936085707345477676),(1490,761192459732680849),(1491,990911779084812436),(1492,135804451725513),(1493,2150158272886700134584118252052486),(1494,6247145584145743035067464222392326),(1495,136905774579814),(1496,123159933731020),(1497,9372085527158065627223),(1498,544996034963906582),(1499,107764153352301),(1500,1067474069576982676),(1501,999917325045104775),(1502,117112150016197),(1503,8560329705974398263431),(1504,170427859460137),(1505,130307229204685),(1506,210015244730415),(1507,1035941177416278159),(1508,990909029500002437),(1509,1531292598890307652),(1510,9408852910117872058565),(1511,1711436585126035509),(1512,169334790332452),(1513,887310291930611845),(1514,139098422493236),(1515,1135034664614199460),(1516,74962108715261972272677032),(1517,111230621277059783142899753),(1518,101165338615944),(1519,11275468849),(1520,210015244755047),(1521,1333122117772058632),(1522,136903627710648),(1523,119688342092276803664707650),(1524,136354474942517),(1525,4058747614811979849750),(1526,572025880273854545),(1527,8523817047),(1528,12544168821175697440773),(1529,68010268698596799529156752),(1530,1819512527668027438),(1531,1139510222869733529),(1532,815249400095998013),(1533,60150036978056947540492422),(1534,101167217795220),(1535,1139534415213011140),(1536,1139534415213011077),(1537,169335864131637),(1538,1657384043412848687),(1539,175933739737141),(1540,623978001639660807331530440857),(1541,8560226109437932413073),(1542,2150190453584401461496005454520324),(1543,207264854622249),(1544,97318457409577),(1545,1319612968828518444),(1546,1711436585126027349),(1547,68727597342740),(1548,1112492474403037348),(1549,1035941177416278183),(1550,5132006768635867448208732695085188),(1551,20871348265),(1552,1013431976714641553),(1553,1711437685778645052),(1554,7859159753297432559769),(1555,21476384816),(1556,14647012054643396198404),(1557,572025879065542709),(1558,2150098843603384418182525842767876),(1559,115464960131184840669831236),(1560,29058629673),(1561,202318663221295),(1562,1711436585126060123),(1563,9150598490336890331256),(1564,1720444885033345118),(1565,1076480171736342663),(1566,21475328045),(1567,21475860525),(1568,633902378470167534939766292628),(1569,9076843046387410321519),(1570,262474118076930293647676858374),(1571,945860547512266535688284921978),(1572,1477232909882040388),(1573,14094924830807067254854),(1574,1720571878760570950),(1575,69827109306390),(1576,76170886942895869164757156),(1577,15385147574503235821645),(1578,202317387915312),(1579,196819494387759),(1580,1148557008704381135),(1581,1144053409076641879),(1582,76170886942901916948562052),(1583,9408956494009484279928),(1584,981896882443313287),(1585,9335065932723052249140),(1586,139102919499972),(1587,6789090944640732332085),(1588,74961702832839809687953528),(1589,1072076023511010966559896256518),(1590,68725315641364),(1591,27716673589),(1592,74357498236005667501695111),(1593,307041169708493862060008480834),(1594,202317387923517),(1595,169337475473461),(1596,1540285504695230534),(1597,9224480039474923405475),(1598,631419546256495266526410383522),(1599,1067481219557138580),(1600,76775866388575340004229286),(1601,74357498236005667501834387),(1602,981897982156275784),(1603,8707908162161957306536),(1604,633901773380113484906470146216),(1605,262463237855265752722788368388),(1606,1564845),(1607,1153060609606656157),(1608,572013783833550889),(1609,37480722203630075017445420),(1610,127558516547717),(1611,1540401503775940681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596370,get4 s2596370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14b426082c307a1 0x13542c88c890a56 0xf462a2848d13a6 0x1caa295c01f0299) (w 0x15b42ca8a13886a 0x1b8a422c8450ff2 0x139c5da46e38892 0x21165f78844976b)) (q (w 0xb0c4fa8bc91349 0x31866308318934b 0xc2a644c0d307a5 0x205c16b839f154a) (w 0xe4c1c6886c954b 0xb0c21a8c888727 0xc7a64cc7cf0e6a 0x326e161807f097a))) (q (q (w 0x172a0dec0ed0379 0x8415e4c9d8086 0x123a010c30d060e 0x120a15ec51b07ae) (w 0x12f447343d793e6 0x27ce5ac870c91cf 0x2b1416185db0635 0x213c09e8a5f00fe)) (q (w 0x88441b85368bb7 0x15b429f8c7d050e 0x20de00682b0850f 0x213c2ed815316b1) (w 0x112428b88168bb7 0x127e4298829093e 0x153c35c86c50661 0x21b2198c7ef0ee6)))) (q (q (q (w 0x1c8c26e83710526 0xdb2391c4271692 0x1bf4391877f13ae 0x15b45ed49d7884e) (w 0x2f6c3a58830993f 0x20c6213837108e2 0x2e24650c1c11925 0xd9c1e889d3092e)) (q (w 0x82c64f883109ce 0x1ab442984270af2 0x275c2a786b50cba 0x111465043678166) (w 0xf444e984971712 0x327c3e784e7119e 0x1ab435a88530cba 0xd9c3b6820b0a92))) (q (q (w 0xcc421385790166 0xf4624f877e86cf 0x20c2391c6fd0e46 0x1ad432e8427193e) (w 0xdb459784969063 0x109c391883109ce 0x153c35a865d0d5a 0xcc41b388a30e4a)) (q (w 0xe0c5a8881686cf 0x1c8e50b84970a36 0xad424185311689 0x20c64f2830709aa) (w 0xe9c1d480491259 0x205c1f08aa50a36 0xe0c1c38469087a 0x109c39184e91062))))) (q (q (q (q (w 0x1ab445f882905ae 0x19743f386b70c92 0xf44059854f0d6a 0x1262dc854f0d5a) (w 0xd7430386590711 0x2e244e98497067e 0x1ad441488530cba 0x139c105854f0d5a)) (q (w 0x1e643e387cf06bb 0xd9c2dc80490eda 0x12619885450982 0xd9e21385b9193d) (w 0x1ea42138a8f0f19 0x200c356820b0ff6 0x18dc35a865d06ce 0x1dd43e2854f0d72))) (q (q (w 0x4aa1b3c3310092 0x234108828f0d52 0x19c1c78097013a 0x2e843d186ed011e) (w 0xeb416482cd1722 0x3644328a730a62 0x1514260870d06ce 0xcc40248755084e)) (q (w 0xb0c644871c8093 0x1bf40248773084e 0xcc6644872a811b 0x1243858a130586) (w 0x152434e8bda86cf 0x109c4a6852d084e 0xea664c87168713 0xd9c02483890119)))) (q (q (q (w 0xea618083a88713 0x12242cb81d5121d 0x19741d489d309aa 0xb0c11485490d6a) (w 0x225c38b43a98416 0x2834309859687a3 0xc64175801309ba 0x27d4350806d1546)) (q (w 0x14b41618c651792 0x109c4a683af0a62 0xf84387835c87c3 0x51c05983a907a2) (w 0x14c42968aa10602 0xe242dc8427129a 0x236024808d06ce 0x109c1618c890e59))) (q (q (w 0x12404687ef0e1a 0x23610489d28093 0xdc41498ba114e5 0x2d2426f84270b72) (w 0x35c0098c1c86bb 0xd741b88293018e 0x137c26e84270b72 0x1cbc39542939692)) (q (w 0x9c4385878b04a2 0x9445cb435d8092 0xf443cb86b302a6 0x9c40a3829317de) (w 0x239a1b3c04906ba 0x2f521c4c94d0a62 0x1c142a786ad093e 0xd9c37f81530712)))))) (q (q (q (q (q (w 0x124138835d084e 0xd9e10c892686bb 0x219412885351695 0x1c34138878d02a6) (w 0xd743f784270092 0xd762c58c868093 0x1e2a1c4c0a30bc5 0x120412143a984e2)) (q (w 0x1a52309c597093f 0x25f45b78a950ed6 0x143c1c3838501e6 0x15b457484d50a26) (w 0xa3c2e1820b0b36 0x1e9424685450e56 0x197435c86c50fe2 0xea43b9854f0d6a))) (q (q (w 0x196602488450f86 0x12a4155806b0d25 0x297c1d4870b04a2 0xaae02486590962) (w 0x12221d4ca971405 0xa4c5d94659859a 0x23fa149c04916b2 0x1ce20bbc2ad02ee)) (q (w 0x184c139817715ce 0x2e842a786b90c6e 0x14d41d783ad059a 0x219453985270a5a) (w 0x5de213847701b2 0x184e166888712c9 0xa4c02481770df9 0x1ae431b8ae70556)))) (q (q (q (w 0x9741d482730a9e 0xa4c0bb84270a8a 0x19621d4c0490556 0x30c435c465982b6) (w 0x5dc37b46958a9e 0xa4c1d480df0092 0xa4c15541778556 0x2e840ba880e8527)) (q (w 0x149c1d783ad0562 0x297c23b86b314e6 0x94406c8bfd0962 0x1a760f781a08753) (w 0xa1c1d48bef0e2d 0x2c141498ad70556 0x12423b81770962 0x5dc14983a90df6))) (q (q (w 0x21120bbc0490556 0x281c143c9a50b12 0x11dc161848316b2 0x5dc02484af0bb6) (w 0x120c1f082868527 0x12bc2ed84770586 0xa4c11481770092 0xbc418b42878e16)) (q (w 0x319406682b11546 0xa1c2138aa1129a 0x12bc09e829302b6 0x1240bb884f0586) (w 0xaf451582488093 0x11541f441778a3e 0xa4e1d588da850f 0x130a155c5bb159d))))) (q (q (q (q (w 0x234c2a442bd80ea 0xf861d583e88753 0x130e26484c71439 0x1c7a264c4ad0941) (w 0x58461645db84aa 0x3ac2258b728e47 0x158c425881901de 0x18fc2f1472f842e)) (q (w 0x1cd22f1c0b30b96 0x27dc397872b0b76 0x214c457882f0e66 0xa843178631105a) (w 0x176c35d80b30416 0x167c2838a608c7f 0x183c2ef88530d8e 0x158c10b822d0c22))) (q (q (w 0x95c31f871c8e5f 0x1dae23984848c7f 0x1a240c18491028a 0xd7c63c47998b92) (w 0x3034115480f94a6 0x245425048178306 0x16e447a48318946 0xca4197839a908b)) (q (w 0x7ec00881be910f 0xfac2a18c1b05fa 0x11aa0fdc32f1652 0x24c04a48cf8836) (w 0x5040a1853691a7 0x1e1c0a3878891b7 0x1240a3865691cf 0x114c17383e891eb)))) (q (q (q (w 0x24562298a62921f 0x249e102814716a9 0xfa4496c5310955 0x15044da49658a86) (w 0xdbc00982fc934b 0xcdc1568bfe93a7 0x2b645aa8013002e 0x114c57c49d7872a)) (q (w 0x27de22788ce93eb 0xa1a501cad307d5 0xbcc5b042878a82 0x9dc5d14a0789ee) (w 0x11543164a1384fe 0x15b42e1462d8a82 0x132250ec5990b2e 0x23b2264c53b08ee))) (q (q (w 0x103c52b48ed8502 0x184c4df82450912 0x60a309c15b059a 0x14d41f44a2b8392) (w 0xac41f44a538a52 0x111420a4a57855e 0x297e02589a9087e 0x298e305869109b5)) (q (w 0x8a4139888d047d 0x2a562568486951f 0x2a5e2b385651445 0x8b2552c27d0541) (w 0x82c4c34ad784fa 0x51c02487d295f3 0x4e613e8138965f 0x2dc29888bd0461))))))) (q (q (q (q (q (q (w 0x103c26a8aa1129a 0x8c616185850b06 0xbb409f8143094d 0x239a45ec74d0a86) (w 0xcda5a5c7890092 0x139c33f4b51883a 0x50c09f89c096b3 0x2d8616084e29383)) (q (w 0x6bc5878487090a 0x2e2625c8143027a 0x4f40a081af1811 0x1c045ac4b918376) (w 0x44005801504ae 0x2e243b28be50286 0x1a2436a81ce96b3 0x20ec5d9c6210d8a))) (q (q (w 0x1c0433f8bc982ce 0x194c0a182550d42 0x44005853d15e2 0x2d643b28be5002a) (w 0x1e41094af19712 0x440d7819f03d6 0x67e0da813f027a 0x1d420f5c53d1101)) (q (w 0x12ec0cf4213918a 0x15e42568bd6833f 0x2d660a1813d035e 0x1d545ac85ad0ec1) (w 0x16dc14e837c8b5b 0x123429e81bb036a 0x307c485437d8b5a 0x95c3298bd584fa)))) (q (q (q (w 0x4400582550d42 0x59c1be8761002a 0x84c12b86530b5a 0x84e008800b002a) (w 0x11c05180230be5 0x16b639f8c2a86fb 0x16b62d68b590ea9 0x16b439e82551721)) (q (w 0x16b610987650af2 0x5412a84170031 0x17ce09e80110016 0x12525ebcb8f0ea1) (w 0x1a2432e8187131a 0x59c41d86210b92 0x16f4567867f09ce 0x1a843b2820b0ea2))) (q (q (w 0x2c12b86530be6 0x1d845eb80150022 0x2bc432a82130b5a 0x84e008800b002a) (w 0x9045c881470e85 0x4f4008814104aa 0x67a2d6c2130e9a 0x1d74246819f84ae)) (q (w 0x17cc5e486528be7 0x442d686a109ce 0x17ce3ae80150016 0x1d845a1843d1521) (w 0xb5c24a84e5154a 0x245c3178b890caa 0x1884311882d0d12 0x19ec109874d1076))))) (q (q (q (q (w 0x1d742d686a10be6 0x2c00a820b02ce 0x1ce2109c6fb0022 0x1bec2468213033e) (w 0x2c3c30d419f8eba 0x2d643b084ad12de 0x1d740cf87550a76 0x67e0da8143027e)) (q (w 0x2092109c3ab11b5 0x150c25184a7036a 0x2c3b088f50cfa 0x4fc0a18011002a) (w 0x1c6c2dc88c68b5b 0x7f428883830ea2 0x4fc09e80790342 0x5435a865d0d4e))) (q (q (w 0x11ba2f9c0110016 0xe0c3a884550b72 0x19742f98653092e 0x2c47a867d0d6a) (w 0x16b42a38011002a 0x19f42a184a309ca 0x50c09f876111ea 0x16b600a80110016)) (q (w 0x642f9c42d16a1 0x186e008800b002a 0x11a41ca8335134d 0x4f40d784550c36) (w 0x6d441282f30af2 0x150c25186a7094e 0x2c00a813f0286 0x2e823aec7510022)))) (q (q (q (w 0x1cf443289b70832 0x25640748249042e 0x1b143a883ab08aa 0x2ab433d85470d72) (w 0x128c17984e50eba 0x50c09f8543094e 0x16b400a80110016 0x4417145ad8eaa)) (q (w 0x1d92171c143027e 0x1d34171853f17de 0x90a171c7550b5a 0x9cc13e873d111a) (w 0x21522d6c13d0282 0x151c356882914ba 0x12ac16888f50ec2 0x4400a867b0a7e))) (q (q (w 0x4fc0a187550016 0xe9c1fb83da8ebb 0xcf61a0833c874f 0x189c0ff84b10e71) (w 0x821a0c7570e7e 0xa841a087590a16 0x1abc41786b90c6e 0x193c31e804b0b5a)) (q (w 0x1cfc35b8649067a 0x14fc25582d1074e 0x4fc0a187550cf6 0x1d842a386ad1052) (w 0x2c00a801111ea 0x1d842d6875d0eae 0x2c00a801111ea 0x214c4c5835b0096)))))) (q (q (q (q (q (w 0xb8c32a85470d5a 0x2c00a88f50ec2 0xd1452f43418022 0x1d942b1899f0b06) (w 0xd0417d84ab0a7e 0x151c357882f0b5a 0x1d3447a804b0ec2 0x1d5c39f8143027e)) (q (w 0x54008800b0eaa 0x110c1a28414827f 0x1abc41789210b06 0x2ab44d4854906d2) (w 0x1d5c39f85ad0ac6 0x1d845068a3a8683 0xeac0a1813d0682 0x4400a800b0cae))) (q (q (w 0x84e2b682128683 0x2dc06c87410d41 0x542b98337062a 0xd161d580110016) (w 0xd143a884551499 0x19ec10987610b5a 0x195c0dd81b50682 0x84e00880150016)) (q (w 0x12c424484ff0ca5 0x17cc2df846a8683 0x26a421e87510e36 0xd162cd85450af2) (w 0x11a41c183350681 0x2c00a842f066b 0xee40a1813d0022 0x5421e80190683)))) (q (q (q (w 0x1ad432e80110016 0xf9446d44ff8a96 0x16842b0871b0682 0xd143b0875109fe) (w 0x1ab435a88530cba 0x270417982130a96 0xb8c09f87550a86 0xd1622a89a48683)) (q (w 0x1d4422a85f30669 0x542a786b50cba 0x50c09e80110016 0x641dc89c105e6) (w 0x19ec008800b002a 0x270417982130682 0x2c3aa813f0a86 0x4fe17180150022))) (q (q (w 0x186c109c39508d1 0x296422a83370d4e 0x44005801509ee 0x54556867b0ea2) (w 0xcd627280110016 0x2e321a0c43d0b45 0x214c1a083eb01d2 0x126c3b2854f0d5a)) (q (w 0x4409f84e505c6 0xf9622a87508683 0x11bc235834b066d 0xf943a885b913ee) (w 0xcd43b0834109ee 0xb8c09f80110936 0x15cc63d43358eaa 0x13542448ba10592))))) (q (q (q (q (w 0x12c4329820b0a1e 0x4f4008800b002a 0x126427284f70286 0xd044c587648683) (w 0x1ab435a88530cba 0x12c3b086570a9a 0x4fc19a874d11ea 0x44005801505c6)) (q (w 0x213c32b413f8eaa 0x5425788bd0096 0x1d5409e80110016 0x1464118413f827e) (w 0x2dc06c86a1045a 0x1aac008800b002a 0x1ae435785df105e 0x12c2a486570b5a))) (q (q (w 0x5447a8761027a 0x138a118c0110016 0x142415042e38592 0xda4301863b0042) (w 0x159419e8a1707b6 0x160c2c385150a2e 0x12c16b87570e7e 0x1abc41786b90c6e)) (q (w 0x192435688bf1052 0x23d43b085470d6e 0x8600580150022 0x14544ce83a70829) (w 0xcfc3ab873f091e 0x122415a8307101e 0x4f42d6802109aa 0x1adc324804b0286)))) (q (q (q (w 0x151c3568829117e 0x5400888f50ec2 0xc1c28282d70016 0x8426a8489056a) (w 0x16b416b8143027a 0x151c35b86490096 0x8c432a88f50ec2 0x2c00a819f027e)) (q (w 0x236a010c6fb0022 0x161433d85610a82 0x2dc1e6840f1242 0x195c1d585ad1576) (w 0x50e00880150016 0x50c3b08b390031 0x4400a800b0cae 0x1ae435785df105e))) (q (q (w 0x2c00a867d0a92 0x10a414c41438022 0x2c6c1218751084e 0x195c0a1873d0e86) (w 0x6ec09e8141035e 0x4400580150cfa 0x94434a86528287 0x504121824104e6)) (q (w 0x1cf40cf86fb027a 0x4f600a80110016 0x4439e80d10031 0x1bec09e800b002a) (w 0x50626e8488827b 0x194c118c1670bc1 0x54008800b027e 0x39e21680e6866b)))))))) (q (q (q (q (q (q (q (w 0xa721a0c43715dd 0x22621d3c1bb036a 0x14542b4848f06c6 0x1cfc41a84e7150e) (w 0x18b43a843db8eae 0x9ec3b083db0cf6 0xce43a0827d04ea 0x29443568853117e)) (q (w 0x85c2a486b90d8a 0xf6e00a80110016 0x2fd4002816d1215 0x234a1f2c7570e7e) (w 0x7f43538079010e 0x1c6c19a8325036a 0x2c37d819f027a 0x18dc15080150022))) (q (q (w 0xf6c05c80bb07ca 0x1ae4362821714a2 0x4f41d381430a92 0x67c09f80210cfa) (w 0x4400580150df6 0x424315825a8287 0x43c25e825a866b 0xdec45d8c0b024a)) (q (w 0x1ec04f809d0126 0x4960da8011072e 0x92439c80e91749 0x1ae405b86c51076) (w 0x4fc353854d0e82 0x2c37d819f042e 0xe9e09e80150022 0x7f40fd81250d4d)))) (q (q (q (w 0x1974124851101d2 0x152435c86b50d8a 0xe0c3b2850309ce 0xa7404984690b72) (w 0x6bc19b844f13ee 0x12342a281bb036a 0x54008800b027e 0x197c5014125885e)) (q (w 0x8a4217812508a6 0x2e42694125842e 0x1c6c0928750827f 0x50c1d3827d0ec2) (w 0x1bec0cf80210cfa 0x440058015027a 0x4616d85ca8017 0x5605c83a50785))) (q (q (w 0xf0a010c36f05f9 0x13a424a412594ba 0xadc26b881e827b 0x3ee07d83f28287) (w 0x67e24882e1091d 0x25620d7c42907a5 0x2c4441241b588aa 0x14ec256896f0946)) (q (w 0x49646681248377 0x24aa0fdc42913cd 0x14f41f442e18ac6 0x2ed45fb8652866f) (w 0x3a433f8ab70d42 0x295c1f587b50a86 0x2c15882af066e 0x3244256867e874f))))) (q (q (q (q (w 0x95412b86a10ca6 0x1b0c5c785bd0aae 0xccc07483e7189e 0x10f40058327065a) (w 0xf964318a8687b7 0x14f42a187b50cfe 0xe9c21e83db07de 0xabc1998b6b14da)) (q (w 0x2c1588327065a 0x150422a8a56874f 0xe9e00583a70cf6 0x150433f811d0cf5) (w 0xcdc3da83e90a86 0x19dc00582b1055e 0x218c3da4337874e 0x2fe21edc53d1032))) (q (q (w 0xa840c48215028a 0x1e4329820b0492 0x1b0c12a810f00c2 0x212c35080d1189e) (w 0x1b5431b86c50bfe 0xf6c1f780e91032 0x19ec5b58a6d0d4e 0x19dc19b843d08aa)) (q (w 0xcb41578333074e 0x2ec400582b1064e 0x2c193832d0666 0xe9e2088584866f) (w 0x14020a1c4130285 0xf6e25384a103ea 0x28f21f3c4e30911 0x12cc51e4411895a)))) (q (q (q (w 0x23541318018882b 0x814158804b0cae 0xccc193832d066e 0x12e447e42638016) (w 0x98c269c6c30933 0xcb415683330566 0x98e2bc800b064e 0x253421480e311a9)) (q (w 0x12643da804b0cae 0x81415882ad0566 0xccc193832d066e 0x10a41e544ff8016) (w 0x15e413184fe8a07 0x2d1449342638452 0xac415682630cee 0xccc193832d066e))) (q (q (w 0xc9c1968bb10016 0xccc642800b0666 0x98e0058327065a 0xab427fc9b70d01) (w 0x12c32b85098562 0xcdc10282630d42 0x2c1998327065a 0x105629d84148a17)) (q (w 0xab4159850b09a5 0xc9c1968333190a 0xf3a269c5790016 0x134c33b89271466) (w 0xccc19b82b1055a 0x1a840058327065a 0x94c390426384c6 0x93c27f865689a7)))))) (q (q (q (q (q (w 0xab415882290c9a 0xc9c1968337040a 0x142227fc00b0666 0xacc20845098016) (w 0x14ec00584ff055e 0x424074897a8823 0x29b446280d10cf6 0x2dac12a81671762)) (q (w 0x104433f84ff0ca6 0xcdc10285090cae 0xccc196832704c6 0x3cc10244118016) (w 0xccc193832d066e 0x5741f344ff8016 0x14260ea897e87cf 0x8b2285cbb90912))) (q (q (w 0x2f3a0b4c3c502d2 0x205c20781451356 0x5a405b80bb0a16 0x1a24536827d0416) (w 0x17fc2ef8875105e 0x70433786670cd6 0x194c1f382d71452 0x23f425684bb0cfe)) (q (w 0xab4151864d0566 0x98c20886a10742 0xcdc10281470cee 0x2c1998327065a) (w 0x140c00c416989fe 0xab415881690cae 0xc9c1968bb10016 0x285a0b4c00b0666)))) (q (q (q (w 0xac41e5426389ce 0x5a43da804b0cae 0xc9c1968337040a 0xa8e00582ad0666) (w 0x2ec415184290031 0xcdc102804b0cae 0x2c1998327065a 0x2c5200cc1690f6a)) (q (w 0x113c58a42a388a6 0xc9e2dc88ce8567 0x291a1f3c8df11f9 0xf3a27fc59309da) (w 0x2ec0a545ad81ae 0x9d410c822b045a 0x1ac039867c8433 0x5c00681688be7))) (q (q (w 0x11c422883911546 0x5a62dd846b06e2 0x2d4a30dc9510489 0x2122315c8af105e) (w 0x18ee1e683d31666 0x18f61d78a8b0cf5 0x60c2fa882d12f9 0x59c2ae88930416)) (q (w 0x200c31e89b708fe 0x9540a2899902b6 0x1f7c44b81530efe 0x18f640987170f2e) (w 0xda326c1671281 0xdd404a40378076 0x1cd21bac09f0077 0x300c13e88150f56))))) (q (q (q (q (w 0x8a40ae81d903aa 0x195e10581828cab 0x59c32a86150b92 0x1dfc0a28acf1006) (w 0x59c16b85fa8c2b 0x109c01b86148bf7 0x43a01bc7f90b7a 0x2a9230ac0d7005e)) (q (w 0x22bc31886558416 0xdc40a827d1206 0xde40981450efe 0x1cd44168a5512c1) (w 0x85c13e89030c1e 0x51412b8a31102a 0x1c5c40980370ff2 0x152c01bc7df0c7a))) (q (q (w 0x225c44888af0d5e 0x18f60a280b70e2e 0x18f41e684290e69 0x18f63fc87df0756) (w 0xfbc1fe83771741 0xdde2a183ab148a 0x25ca32fcc711479 0x49a333c54305e6)) (q (w 0x47a335c0a7015a 0x19be09784018802 0x4e233fc3af1481 0x9440874139842e) (w 0x12440a81390f2e 0x200c23f865e8d4f 0x16c293853102ce 0x96c3d1886512fa)))) (q (q (q (w 0x10a4087810707a6 0x11fe3bf80d30eca 0x75414a82370c25 0x2054094812f04d2) (w 0x1fe2019c03301a6 0x1abc41780330852 0x1fe2019c0490a96 0x1ae4362854508fe)) (q (w 0x11fe3f680330a96 0x3041a183470051 0xd6c2f28627000a 0x27bc0ff8565008a) (w 0x18ac2c3899d14ba 0x103c219842113f6 0x1abc41787bb101a 0x62414f86ad1052))) (q (q (w 0x20542a586b90bfe 0x1f7c31e87ed0092 0xebc1e68145006e 0x1bd4033867b0142) (w 0x34c019847f00c2 0x1f7c31e87ed0e2e 0xa639a877f006e 0xce094895d025d)) (q (w 0x1cd406981450d4d 0x11403c86f4808b 0x1fb401b87df0052 0x41a014c7170c7a) (w 0xde03081811292 0x31ca022c0d30e6d 0x113c59440c1870a 0xd0e23b8a948253))))))) (q (q (q (q (q (q (w 0xf32162c2c50b59 0x2cdc40a43478842 0x6ba23fc27d0e6a 0x2ebc24e41af81a6) (w 0x20740ae449d88ee 0x1f4c46287de8b5b 0x1d1c46287f68c27 0x1fe451888148c7b)) (q (w 0xf8a309c6130c7a 0x19e415d86891302 0x3cc224877d02ce 0x22544af42bb85ae) (w 0x2f4c1e746798f2a 0x266441d88008d4f 0x1cca355c62f105a 0x1c6e51886fb81a6))) (q (q (w 0x1aae10586ab0541 0x12ec360861f0fd5 0x1c8440083b90c26 0xc43cf461f9462) (w 0x6bc545810f079a 0x1aec35546c18852 0x1c6c30f86c10efa 0x200230fca310ec2)) (q (w 0x187c33c46ab9222 0x18d233cc3b91462 0x59c27382a10f32 0xc54400827314e2) (w 0x149c29d888f0aa6 0x82c1dc88950c26 0x1df430f879513c2 0x263a2a9ca310cf2)))) (q (q (q (w 0x42454582ad015e 0x2a2c1584613936e 0x1a9a309c613075e 0x15743098615172e) (w 0x187c3ca88950aa6 0x154e51887610772 0x32309c0f707dd 0x2ae230aca1f05ce)) (q (w 0x22341e6461f814e 0x1a9e1648b0a8cf3 0x1c6e3cd89011031 0x294413b8c130299) (w 0x19cc2c3801f0392 0x17fc41781870306 0x2794351869b0d8a 0x294234dc1670416))) (q (q (w 0x179c2e78c570a3a 0x61c0c1801f029a 0x1a6436285ff117e 0x1a8e0b3820b0d46) (w 0x1cde1ca838f15d9 0xb741fa873f8dbe 0x1e0413b86a3092e 0x2642351c3830f1e)) (q (w 0x1e5c36f873708a2 0x135c26c86a3130e 0x82c3c783830d36 0x1e5a34dcacf0f1a) (w 0x10f457684571192 0x11c4237842d083a 0x2b3c3c681670d36 0x15fc60285ce8d37))))) (q (q (q (q (w 0x1e6c0a6869b0bce 0xa8461f801f04ee 0x197431781870306 0x1e3c310882d0b92) (w 0x82c567878d02ce 0x117a351cafb0ece 0x14b441c849b05ea 0x3a422a83ed07d6)) (q (w 0x1a8c4be824d0f12 0x1e3457d876702ce 0xbd629c84b9159e 0x10f4235840f0d35) (w 0x1e5c4c388c90f36 0x1d9c0b3820b05ea 0xbd6567878d15f6 0x239c0a3888d1669))) (q (q (w 0x126e17a87950f12 0x217c13985610bb1 0x2bb426e85990b22 0x1b7a2ecc79518c6) (w 0x126c4fb85d913ea 0x151417a87950416 0x2b3c3c68afb0ece 0x1e2422488c885eb)) (q (w 0x155c588853d0f2e 0x1e343b3816705ea 0x23e217acacf15f6 0x1766273849b82ce) (w 0x149415f82c30931 0xcfc5d142bf8a4e 0x1444287825f07c6 0x4340fe887d01d2)))) (q (q (q (w 0x5ac03c8929034a 0x125436f851b02be 0xafc3c2874504c6 0x1e0439e824f0f0e) (w 0x139c24685630f1e 0x197433486cd105e 0x157429e87890da2 0x1d9c25d854510de)) (q (w 0x1b1436786870bb2 0x16f43ca8be10daa 0x69617a85bb0f2e 0x21c31b8c27025d) (w 0x41c40c80810daa 0xcdc52280c3087a 0xb2c285803284bf 0x97c06782638112))) (q (q (w 0x1cf40948aed085a 0x1d9c10584770f2a 0xca42168ae084bf 0x1214538812e892b) (w 0x23f420e8a15006a 0x3fc19b849515da 0x28f4179825f01ee 0x16ec3cb8b210e02)) (q (w 0x12b423b85cd0a76 0x6943c689990bb6 0x20c212fc2f50b7a 0x12141bc84e3035a) (w 0x23f41638a1505f6 0x2423b865f00b6 0x126421682628933 0x29c4335426388ee)))))) (q (q (q (q (q (w 0xd0c24283510c72 0x98c35080ad0b5a 0x14ec32f80ff00b6 0x176c25684770b9a) (w 0x16f40d2878d1332 0xb3a131c25f05ea 0x28f418982fb12b6 0xdcc1ed44999366)) (q (w 0x22c41788831063a 0x34c06182cf0d42 0x16ec47e8499020e 0x12b423b85cd0a76) (w 0x6943c689990bb6 0x98c12f82f50b7a 0x1740d681ba8933 0xb041a882fb16ca))) (q (q (w 0x1761928477095a 0xf6c02e84e11539 0xbd42dd8499064a 0x11dc25685cd0a76) (w 0x17612f81a50f1a 0x1740678c95020d 0x11dc4cc85db04c6 0x1760d2878d095a)) (q (w 0x24a0d2c0cf020d 0x13b4341425f83f2 0x3e407b86a084c7 0x12660b388c885eb) (w 0x23e2270cba90aad 0x1bfa285c6c50d0e 0x2ab202ec78b00ba 0x87439145ad8f06)))) (q (q (q (w 0x1b5428586ce8bb3 0x81c289450b8b3e 0x176e4128830840f 0x2ac1f684050a6d) (w 0x2bc29b40ab814e 0xf341e783ff06ee 0x11dc2a183ab0156 0xbd41f740ab8012)) (q (w 0x150c35080e305f2 0x296459382fc815f 0xdde1d4891c81c7 0x2bb212fc37f04bd) (w 0x1c7a1e7c38b170e 0xffe1a58aed083a 0x1e2c1ff838f0dbd 0x101641c882687ff))) (q (q (w 0x1012334c05d0f25 0x19921b7c37306de 0x14f41f04405959e 0x1a1e53b85868ccb) (w 0x1a6e45f88531895 0x19e437f46a389ce 0x19e63c383ad07fe 0x123a380c0251235)) (q (w 0x7d4253474385a2 0x150c1768477095e 0x167a27ec4fd0a02 0x11544224745907e) (w 0x1d5e03a8a7c8e8f 0x53415c80230789 0xb96172830a8eb3 0x1d7623b84b1177d))))) (q (q (q (q (w 0xffe23783ff08d5 0xa4a3b2c2f915c9 0x1e2a17ac2f501ae 0x1d9e17a83ab0d62) (w 0xfb23cdc0d3020d 0x2ab421e87830a86 0x152435688531032 0x1d9c3cb82f50756)) (q (w 0x1a8c50c8a868f3f 0x1e344e686a390a6 0x300435980c7015e 0x1e7c3ca8b390f16) (w 0xbd41d587670f2e 0xaba057c6ff0cd2 0x199458c873b014e 0x113c2298aec814f))) (q (q (w 0x19962b9845e85eb 0x16bc54481f711e1 0x29c45346698ada 0x2612053c3ab157a) (w 0x1cee273850b0a2a 0x1d9e00480cf0929 0x1e7e23b84b11609 0x1eae01a8353059d)) (q (w 0x1e1439280d10e09 0x1df412b87148f77 0x129c1898342901f 0x11dc25c818f032a) (w 0x57c621418f8a76 0xd6240bc1870a1e 0x76c121481d92ee 0xab240fc157090a)))) (q (q (q (w 0x62156c4871286 0x247a156c2ad02b6 0xb2c0a0483f8762 0xf20a0c15b001a) (w 0xb2c244484581b6 0x29c4244484982b6 0x21562188596909f 0x217e37e820b0a1d)) (q (w 0x32606480db0031 0x218e38381470e11 0x223e3b781470ee1 0x22563ed81470fd1) (w 0xd5e1ab83531539 0x20646198c351131 0xa84283859e912f 0x1ab442986b90c6e))) (q (q (w 0x20bc13e856314c2 0x35c19645078d5e 0x109443648bb818e 0x14645c548bd8832) (w 0x1276256849c918f 0x56c11f82230031 0x15040da48c9848a 0x10bc2dc8668836b)) (q (w 0x82426e8b92919b 0x13b42b085691132 0xce42d185a109de 0x114c17a8a0f18c6) (w 0xbd63c0878f087a 0x9fc15081c70b05 0x247419f8b98919f 0x1924357882f067a))))))))) (q (q (q (q (q (q (q (q (w 0x11ba19ec5470d6e 0x14f44b1433f889e 0x1276246849c91a7 0x2cd2193c451064d) (w 0x16f423d48db8b7a 0xace1d882b288f7 0xdba309c3b30c25 0x2b34615436f88b6)) (q (w 0x239e20f89d891bf 0x298a47ac38f13ad 0x2424a48f9898a 0xf3e1c883ce892b) (w 0xd020ddc4770375 0x219c38943418ada 0x99e133829690cf 0x27c04b81ed0125))) (q (q (w 0x2f3c2eb862a83db 0x9f441782b5077e 0xcc0ea812e852f 0x2ee401941d583ae) (w 0x27e438041d78c72 0x1e521dfc3c10786 0x175435745d788ea 0xefe62983be8bab)) (q (w 0x240a315c00d0031 0x177c1408c230396 0x72e357882f0d72 0xa06217828f025d) (w 0x1c0625782c7090d 0x1a4e07b80f90d25 0x21e2130c2610491 0x21e62a18477095e)))) (q (q (q (w 0x1efc2d281470f99 0x2bec3b689e102ce 0x23143e78545113a 0x1a0a2d2c78504aa) (w 0x12ec469489d84ee 0x1e143e3824f0f82 0x3644af424f8f7e 0x93e3c285bd049e)) (q (w 0x2a2c087802f0821 0x1c9444f87bb048a 0x1eee3c2825504e6 0x1eec5cd89870f89) (w 0x1f34127876d0416 0x95446287cf0b7a 0x16943e2424f8f0a 0x954127855b0a76))) (q (q (w 0x1154596424f8f0a 0x150422a8b148b4b 0x1f1e2df83708f77 0x2db244fc0cb1401) (w 0x27d42388901872a 0x34c12c491b9326 0x1f8c0a387d51462 0x246e21785bd1236)) (q (w 0x247e0a380490fa9 0x10bc238899311e9 0x1f5459c870c91eb 0x96a48fc91f0fc6) (w 0x484068809510fa 0x14c02b8bbb021a 0x2462495c3eb0042 0x2adc199878d051e))))) (q (q (q (q (w 0x1c3449580e901f2 0x4542de83970ffe 0x2304089899308d2 0x1f8c2178755089e) (w 0xe3c4804113828e 0xad426e83589203 0x15a4276860d0782 0x1ea42d085a31042)) (q (w 0x214c19c85790ff6 0x151c35786ad10ea 0x2db404385bd0ffe 0x11a4238843d08a6) (w 0x169440181131202 0x44e0a387e3085e 0xd661c7845308d1 0x23d42de891f0ffd))) (q (q (w 0x5c40d0460d8226 0x246c240887d00d2 0x191447385910512 0x15bc632833308f6) (w 0x227c31d890101ba 0x1ffc2de84711146 0x1f5430687e30092 0x44e21787550226)) (q (w 0x102c1f4839105f9 0x14b4291832508ce 0x44e08986ec8513 0x8420e5c1cb0a95) (w 0x1dba108c1b1036e 0x156a199c77d0092 0x156e02e840b84aa 0x1cca2c8c4290e65)))) (q (q (q (w 0xf32306c349035e 0xdc458483ad0df6 0x10122c8c5910c1a 0xd2c1b78b090ae6) (w 0x11542dd846b08de 0x18ee1b7846e8c1b 0x1bee2dd853d158d 0x11ba3aacac70f99)) (q (w 0x20023d4c46b0696 0x3cc3f5487d959e 0x1df44048a689147 0x239e3ee87150fd6) (w 0x1fac1b6817717d5 0x200431e881509ce 0xafc1b541778e42 0x1df447381770f9a))) (q (q (w 0x203c3be81eb1146 0x1644212847082ef 0x1c542ad8b7f0fba 0x16ec22b84511612) (w 0x13220f5c43d0a72 0x208427283e305a2 0x210c36286d50b46 0x154c12a8795109a)) (q (w 0xafc42c87dc857f 0x5f407982bb1002 0x7ac40a843d02ee 0x23144cd41eb8e2a) (w 0xafe12a85530fba 0x18fc56782bb1001 0x121215dc17702fa 0x11ac298855503ae)))))) (q (q (q (q (q (w 0x34c21483cd03aa 0x5dc0be82550576 0x7ae3ee871503d6 0xaee38a82bf0bad) (w 0x1f740f585530e29 0x3cc2fd41eb8576 0x156c56782171002 0x16ec29c81770e2a)) (q (w 0x14e43aa81eb102a 0x1e9a15dc60d0fd6 0x1fac4ca82bf81e6 0x154c3ee82bb102a) (w 0x2a1c400436b9136 0x1f3436286d5160e 0x1fac4ca81eb109a 0x9543ca82bb102a))) (q (q (w 0x10b4399436b86d6 0x11bc19f84531612 0x21f219fc47106d6 0x5dc235843d0932) (w 0x1cca15dc2bb102a 0xe3c37944c99326 0xd2c2648b090b23 0xaee1b5833f0576)) (q (w 0x9cc35d89190de5 0x3e407b8a350cee 0xe54379433f81d2 0x82c19f81291612) (w 0xaec2c8853d08ca 0xafc40a436b82ee 0x11243f582bb0b76 0x1fac15d85bb102a)))) (q (q (q (w 0x19c37942bf86d6 0x265c062867706d7 0x17412a810d0212 0x126435587cc8993) (w 0x3e44ca87eb03d6 0xaec2dd881502ee 0x3dc4ca84988b23 0x29bc48886771002)) (q (w 0xaec2dd881502ee 0x1bca2ebc2550b22 0x1fac57f8677155e 0x20542eb87cd03d6) (w 0x9542c882bb0b76 0xafc02e84c90b23 0x16462c8805c857f 0x1bcc2ebc2d11815))) (q (q (w 0x12e43f5899507c6 0x1fac1d081eb0f9a 0x212c3118917057e 0x3a42dd88150b22) (w 0x6c408f460d8576 0x1bc041893f024e 0xcfc06786f3083a 0x183407c80f70cee)) (q (w 0x164451a82730d76 0x5dc105817d01d2 0x15dc370411f857e 0x2d6c097826904de) (w 0x30c43d8081010e 0x118424c87331002 0x2bf41f68b09087a 0x5dc0be86770766))))) (q (q (q (q (w 0xaec2dd88150452 0x9a629e811f0252 0x9a419fc06f0de5 0x14c43b2426986d6) (w 0x13543cc436b9642 0x139c0b3820b0e76 0x1186400883b0c42 0x30c067867706d6)) (q (w 0x434083863f0aaa 0x16ec40a811f02ee 0x692134c2690576 0xbc433b41a580ea) (w 0x694083831d0186 0xd0c45981d486d7 0x19dc20a831305d2 0x23441b5806d0206))) (q (q (w 0x14ec53f84770c7e 0x47c15f817702fa 0x7ac3e684b90452 0x16ec40a82690fd6) (w 0x1f3425c84610576 0x5dc13487eb03d6 0x132415d85bb102a 0x14c42424103823e)) (q (w 0xf340eb81d5023f 0x18fc2aa80d30852 0x40c3ee855304aa 0x1c540bb817d0576) (w 0x5de17d83da8207 0x1ab436288bf1055 0x59c2a681eb8d72 0xaee073861484d3)))) (q (q (q (w 0xafe1d684191299 0xbee081804b1021 0xc4e06a80c50ced 0x28f4192800718b9) (w 0x1fda1b5c47707b6 0x1d43e442fb85f6 0xb7c07a897888c3 0x13261a78a9c85bf)) (q (w 0xca2a9c40f1231 0x2a7424287ab029e 0x1fda2bbc47703ae 0x19c33b45918206) (w 0x3dc33b460d80de 0x1c0c2df467781f2 0x252c23484710f46 0x1d8419287330852))) (q (q (w 0x2192355c25501b2 0x1a9a39dc3ad0832 0x1b04399475581b2 0x1aaa3ccc0d90ec2) (w 0x1d5458486f3071e 0x1aae3fb87990e76 0x25923aac0e91565 0x200422982e704be)) (q (w 0x57c0b381ed129e 0x1bcc12683970106 0x1df42a486b90d8a 0x3e407487f70fb2) (w 0xbec3f5867700ea 0x1e6639986ab0fba 0x1fac0878aff1361 0x94435587dd05f6))))))) (q (q (q (q (q (q (w 0x35433b810c8f47 0x1e8c06289b104a2 0x1aac3ee82fb0fd6 0xe8c1d282a48f47) (w 0x2caa3d3c3c70786 0x303c40047c981f2 0x41c06887328fb3 0x1fac379860d01f2)) (q (w 0x3c35587dd05f6 0x150c176892c901f 0x59c272880110f6 0x214c49a85a302be) (w 0xbb43ec48218d5a 0x208421e83eb05a2 0x152417d87eb0f32 0x1aac3ee87a30efa))) (q (q (w 0x35419f81068fb3 0xb446078801148a 0xbec3f5876107d6 0x1aac3ee87a30efa) (w 0x28430686f2867f 0xc341858361054a 0xfba152c80900c2 0xa9416884ab0a62)) (q (w 0x13944008543020e 0x15a4023815f02ce 0x168442089350b46 0xbec3f5833f087a) (w 0x1ab4429880f0626 0x1df42a486b70c92 0x1f3435587dd0f46 0x2b2a152c8150fb2)))) (q (q (q (w 0x87c0b28443017a 0x93400d83690a3e 0x19dc5c688410492 0x1edc40482a501d2) (w 0x1b1417d87eb0452 0x214c35788750d72 0x1df440a85490d5a 0xa9635587dd0f46)) (q (w 0xc2e07b83b30d61 0x11844428313020d 0x1fac15287f70616 0x1e6435587dd05f6) (w 0x9cc2a983c2867f 0xa8439980bd0de6 0x87400281ff0036 0x9240b2851f043e))) (q (q (w 0x1df43db8809049a 0x18dc36288750036 0x19dc2a686b90d5e 0x1fac3d1822901d2) (w 0xd8635587dd05f6 0x82c35c85ff17c5 0x2004083854d00c2 0x1df408d82f30626)) (q (w 0xd844e384550f46 0xbec3f582a50fee 0x202230c6ab0fba 0x41c5dd860d1092) (w 0x14c419f830b0f46 0x11845848bc30d62 0x11542a083610252 0x1f7417d87eb054a))))) (q (q (q (q (w 0x122219fc7f70d56 0x14c15a810d0476 0xcfc05b8313078a 0xe7c4e386af10ea) (w 0x2c245e186b10a62 0x15041b0812908c2 0xbec3f582a508aa 0x153c3fb86ab0fba)) (q (w 0xa942c88810854b 0xacc08d8aec854b 0xcfe17e89748627 0x103c48e436195da) (w 0x13ac0b1849088c3 0x12460b3850a82c7 0x20b441489450491 0xe3c15983608aa7))) (q (q (w 0x122a1b0c737072a 0x1ec5fd460d869a 0x19de07483eb05de 0x147428f87630505) (w 0x15b42e246ab8bf6 0x1d8e0678b408ec3 0x932103c4d9040d 0x1b140b38c0f144e)) (q (w 0xd145a547998d72 0x1e8e3c5805d0f26 0x12c36f86790e6d 0x1e2c02e87930f12) (w 0x1ede21484688cf3 0x1e2402587870e3e 0x1743c986790f16 0x19e421e8aaa8cf3)))) (q (q (q (w 0x19e602e87930f12 0xe1c26b8c750b05 0x19e422a83fe8fb3 0xc321ffc78b0f2e) (w 0x1a84168801b193a 0x1cdc3028b2712ea 0x1b7c0f0821f043a 0xc2c1268249187e)) (q (w 0x1b14324865d0dfe 0x1ae435b86b50c6e 0x1e3c1e787850a92 0x15043c584550f02) (w 0x1743c987970cf2 0xe5c1b043cf8706 0x1e5c33c85410f16 0x19921b0c3cf0dbe))) (q (q (w 0x138c08f43cf865e 0x83c0c98199104e 0x43c04f837b04b6 0x1bc0678083129e) (w 0x10741898aed0d42 0xc2c234871f085a 0x15043c5845500ba 0x1bfc2bc87970cf2)) (q (w 0x1c7a08fc6df06c2 0x16e43d181f70c8a 0x1cf408f87950c5a 0x47e33c87970f16) (w 0x424083819b0981 0xad405b82f311fa 0x10b455883c315da 0x1e4c0da8787081e)))))) (q (q (q (q (q (w 0x115459489c700ba 0x1ac4298839f0a82 0x1e5c33c811f01d2 0x1cfc234419b8f16) (w 0x16e437f8b290336 0xc042a0845507fe 0x1e4c2a686af10ea 0x19e408f80e900ba)) (q (w 0x66e3c2878b0f2e 0x66c59482bb138d 0x15043c584550e7a 0x47c07487970cf2) (w 0xbd41f5411f8e3e 0x1ae431b878b01d2 0x2d2c2a686ad10a6 0x1743c98795023e))) (q (q (w 0x9340af89648337 0x2e3417a84e50f06 0x1ae436286370f16 0x2d2c2a686ad10a6) (w 0x66c02e8793023e 0x57c3aa419b8f2a 0x1743c9896507d6 0x10f453241f789ca)) (q (w 0x47c2a481f70d5a 0x7de02e87930336 0x7dc189cb4f0f11 0x1e4c0cd811f0a92) (w 0x2ab408f41f780ba 0x1743c981f70336 0x66c02e87930b5a 0xc4c2a4419b823e)))) (q (q (q (w 0x7de08f805d0f26 0xe0c282846108d1 0x71449786828627 0x308c48e85130776) (w 0xaa21b0c4ed09de 0x87449782490082 0xc1c15c83611446 0x1e2c3148313061a)) (q (w 0x1ae436286ad09de 0x1adc32486af105e 0x10f42a486b50cba 0x1e3c276864f1352) (w 0x1743c9833d0f02 0x110c0cd82d1023e 0x2bc17687870f0a 0x12340cd89a903ee))) (q (q (w 0x2ab402e8793023e 0x10602e8793023e 0x11a2057c2a90789 0x9bc41f41f78706) (w 0x11a436f87371182 0x18dc42982f508ee 0x318c2a686b90d5a 0x1e545a5854305e6)) (q (w 0x1e4c08f878b0082 0x1ab2020c19b00ba 0x66c168854f0d36 0x10408f87830f1a) (w 0x2f1a020c05d0f26 0x4cc40c405d86f6 0x47e2a586ad10a6 0x8740f386611131))))) (q (q (q (q (w 0x47c124824d0a3e 0x18dc46786c5155a 0x1abc41785630d72 0x214c40c84430896) (w 0x123a08fc54b0d5a 0x115c102419b86c6 0x231c28542f588a2 0xa8c009431382ce)) (q (w 0x15cc2d742a38566 0x874132433d8a7e 0x1e412d42658ad6 0x2fa1b0c1070212) (w 0x52c2f585e51306 0x116c4f140bf8046 0xdee48989ba8297 0x17621ddc0f90ec9))) (q (q (w 0xbec3ee43c3843e 0x11641e743ff8fd6 0x374065801888c3 0x37637187d08197) (w 0x13cc0b58a0503d1 0x159c4ce416b83ca 0x1b400c44f384f2 0x2ca22b5c1a5020e)) (q (w 0x622d6c54108b2 0x29bc57f85af8f92 0x1796560896a8bb3 0x1c221d4c3a91845) (w 0x1f7a330c7070096 0x1c9a332c7ed0096 0x2d5233cc7290096 0x1f52102c2050096)))) (q (q (q (w 0x49a34dc7e30096 0xa9438a466f8cde 0xb6016832c8d43 0x1212358cb2f0fc1) (w 0x12b423b834305c6 0x75c0ea848485c7 0xdaa36fc42901a6 0x2094525891310d2)) (q (w 0x11dc29d88310376 0x6ee56785bb095a 0xd0c11d8237025d 0x18e4271835506a2) (w 0x2a944358a60846f 0x89e113883e86ab 0x5da37fc4e316c9 0x7640ae8325000e))) (q (q (w 0x14ec54e834311fa 0x27da0bbc4ad08ee 0xb2c00641d98b7a 0x2d941a886fe8597) (w 0x1cde0068c5c8e3f 0x166239ec39508e1 0x9fc305473f885e 0x1c9c0a387288eab)) (q (w 0x10b420e800c8f03 0x3c607887ec8f07 0x10540fa80511649 0x2262028c47712de) (w 0x85c56b41f58676 0x1056637860e8677 0x6ec0d6871f02ed 0x2d820bbc4ad08ee)))))))) (q (q (q (q (q (q (w 0x6ec1a18485035a 0x85c115814508ee 0x1fb413e84150966 0x1c5c3fc81770082) (w 0x51c17d80f112d2 0x1bd2078c3b90fda 0x57401780998132 0xd5c1a8834d0686)) (q (w 0x7bc0fc86ff16ca 0x12741b58825035a 0x14ec2bc8477095a 0x5de0be82290772) (w 0x26844f78009044d 0x6dc27d8b6509ba 0x27520ddc477035a 0x20942808a3d064a))) (q (q (w 0x12b424e81bb08ee 0x205407883b90a76 0x5de114817d02ee 0x2b3a0ddc5bd1245) (w 0x173438b41ef8b82 0x1020bbc1770efe 0x5de38b81771736 0x21e40c781731649)) (q (w 0xbb424e8a7f145a 0x14ec07881770966 0x88c066824281e3 0x63e12c899882ef) (w 0x41c3b180670561 0x9545cb83cc844f 0x3c43ef80290e2e 0xd5e078822907a2)))) (q (q (q (w 0x18fa1e8c44f1741 0x2b3c4ab82590dbe 0x5f423b84ad1332 0x3c43ef87f90a76) (w 0x255438b435786ae 0xd5c3bf84b5082b 0x26cc04c43578a76 0xdfc20a853b147a)) (q (w 0x74c52588250a02 0x162431c84e3035a 0x11dc256849d090a 0xd3c07880290a76) (w 0xa41a18acf06ae 0x82405f402981e2 0x30ec18e40998d8a 0x311a05fc31b094a))) (q (q (w 0x237435f815f10a6 0x8aa078c5631242 0x18dc2ef82a10132 0x135c5f34099842e) (w 0x14842c188190c52 0xe7c04c86c70daa 0x158c10b80b3091a 0x212a04cc27d0e5e)) (q (w 0x11cc36286a507b2 0x3c438d86c70d7e 0xf3420784291242 0x2dc2b182170132) (w 0x266020827d0e5e 0x229c18a841916d5 0x26438483ab0cce 0xa413e872f016e))))) (q (q (q (q (w 0x155c2de85bb0b22 0x1c3c38380410e16 0x5f429d825704a6 0x2eaa04cc999096a) (w 0xa6c220844705b2 0x85c0598b7f0f22 0xd5e2e6870a85b3 0xa21ecc5cd0ded)) (q (w 0x105604c804108ea 0x105423ac5cd0e11 0x12ce6368040882b 0x15dc20e842d0e6d) (w 0x2b1c1ec84b3016e 0x10542dd847716ae 0xee425a853b08ea 0x134c1ab85790132))) (q (q (w 0x16442e6886286af 0xd5e04c83b906ae 0x18744b681d70ed5 0x158c0af818b1216) (w 0x10413e872f016e 0x6ec43c85768317 0x2dc1de818b096a 0x2641dc87210e5e)) (q (w 0x12d41ab81bb081e 0x164437b804104fa 0x134c38584b50376 0x6ee58880288317) (w 0x62e25a870b0316 0xaac014847701e1 0x9f410b84b50a76 0x1c2c0c584d30082)))) (q (q (q (w 0x20fc1358aa881e3 0x132442e426b88b2 0x31f41358b6b09ba 0xd5c25a853b16ae) (w 0x1b82135c79f08ee 0x1bba112c571044a 0x212c115822f01de 0x85c05986c50bbe)) (q (w 0x198c36a8c2e87b3 0x128c0ef84e507b2 0xecc112813b037e 0x51415a8a150142) (w 0x14ec26e8907153a 0x2642698041096a 0x1d7423b818b0e1e 0x9ac014879f06ae))) (q (q (w 0x62e00580f10e2a 0x13ec5b581d90e15 0x89409d81bf0946 0x14ec0aa86810766) (w 0xd5c3ae8477096a 0x21e2135c00b0f3e 0xecc16782250276 0x128a004c79f0012)) (q (w 0x4ee09d81bf0d3a 0x1bdc486875b0e15 0xc409d81b70ae2 0x9ac1a180090d02) (w 0x11dc3ae879f0316 0xd5c1dc84b50a76 0x3c438a80990016 0x3a40af87bc8013)))))) (q (q (w 0x2204cc84b1216 0x3e400c40098b9a 0x57c47482e281e3 0x139441884a3035a) (w 0x18cc42985f90b3e 0x12b423b853b0c5e 0x2c741c787b68277 0x2e8440f82f70b66)) (q (w 0xf4c1568b3d0a6a 0x227c09583cd025e 0x9cc37b842901be 0xa42b1813b0542) (w 0x12b44cc8b1104b2 0x82c477871508ee 0x2437e800b0a76 0x277))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1823994134176776196),(4,16711999657),(5,163),(6,119860593524869),(8,119989687954832939647385604),(9,119860593524871),(10,1531274456545533971),(11,119860593524883),(12,9798992004),(16,1035942826683719814),(20,139654688727166),(22,7637681711578803675270),(25,76170444013856571673182348),(27,93697396390380551555817481),(28,8560307180278673342613),(29,7711671364700213444744),(32,1474612),(34,1013427028240867481),(36,139102516093015),(37,8120885333),(40,628948804407832819668679704744),(42,13825794191),(46,126457260597391),(47,8191322753158112985223),(70,1657394489109307437),(76,93700311349837536414974005),(83,9187478468785342161058),(85,8523382168584002486419),(87,6896281734222448145957669121867780),(89,67),(94,234198726703366148),(95,574474001738184940913291231367),(96,37480611536681379645956162),(100,99516339626118),(101,117108525670534),(110,117661972291668),(113,631423777459952433327421112520),(115,1013431975708008605),(120,968358042658816132),(125,609133602644441523648273203334),(129,138555177050236),(137,1139537164662710374),(140,1013428127148482695),(141,999917328669024391),(142,69827377963111),(143,4686036011203215138882),(146,4612231004565539356692),(148,1108009218089869462),(154,15089819494550180372486),(155,1153061707440685271),(156,68727597342756),(157,1121523315909501080),(158,1612345296749641766),(159,14647097636781151133702),(160,9335070434673412186245),(161,14021056788617746817097),(163,16979255381),(165,9408956492909435781240),(166,1315079681447600132),(174,810742502202318980),(177,1612345298024521769),(180,1148554809278431433),(181,128462463042712374295805999),(183,10847144907794660253702),(187,959370086870974611),(188,105014636109975),(189,126455716831366),(191,1950091627557437481),(199,1121523312889233560),(205,13208364209366475989071),(207,886463599641378489965073776712),(210,905309847033135237),(213,37480611392548597437677612),(215,1013427027301343385),(217,1612356293946564646),(218,1148541614467752086),(220,8120664112),(221,1121523866068066430),(222,1787976885251268612),(223,102266259734690),(229,572025880273395757),(231,14094924830807067254822),(234,76170444013854373186871444),(235,9298226487219660759188),(236,1139547610023682263),(240,202315508604967),(241,1612459097813557295),(242,170427658133519),(244,15680227885003563122702),(245,1697913689065439254),(246,7674773355910401163398),(247,1144052860529205472),(250,4237604392511168465614293986215336967884095532),(251,123709958094929),(253,1013428127954018461),(255,1819512527466668073),(258,8043744303019680432249),(259,1657393387718156329),(264,12550807720),(265,1013431976714674321),(268,93098061391703900307161128),(269,1148557008301424797),(275,522459663867091640850098307217),(280,66527366127657),(283,623997044176899793384507801757),(295,9187491968584946090036),(303,16040190086),(304,170428396429334),(305,21104030009140724628202379155176013868),(306,1878070867628875802),(307,77380661402825823907905692),(308,544992184458616854),(310,32038674249289998237212676),(311,12081062043),(312,8120885301),(320,9335065910729531097228),(321,1612345298024710185),(323,1148541614467727558),(324,633901168695811224612172914893),(326,9445872477612233072813),(329,118211795386501),(331,126039076547071979991506965),(333,47832782774292),(337,9076811512392852275335),(338,138550613057660),(339,262474421489161483201370275844),(340,32039670540121858879045636),(341,140204444541153),(342,70126036425336046155350150),(343,896305396087570564),(344,950348591616016516),(345,1108009218089869447),(349,557140121105158536195325837469),(350,7859218300090709098629),(351,123709756711113),(354,959382182840967301),(357,119860593467525),(359,954875284611965060),(362,1612345298024783945),(364,32039744336104253259481141),(366,33551491928950896100589612),(367,3800470679781908987911),(368,14095024016102882517052),(370,6653437517734143558468562321473542),(378,9408852910117939150934),(381,138546787311701),(382,1035941177416278150),(383,1035945575865442438),(389,1148541614467260563),(393,572023680512352297),(394,117112082899092),(401,15053020595190753755202),(403,140204712927451),(405,120960574529669),(406,932334193106534532),(408,1008927277105840281),(409,6198664521646495924264),(410,9150490383051354456212),(411,118207298977924),(413,169333179719700),(414,9445881510652762874046),(415,609136020865056176126933139590),(416,1148557006959247517),(418,1148557009174143191),(419,986405430476644500),(426,563017030878797872),(428,1013430876867518609),(430,77682819007700592556933288),(432,9150395792615571357841),(434,115465033918169381509677135),(435,93089723346285693870686214),(437,5152356035464822355339122040160424),(438,572013783833829449),(439,1153061706769506511),(440,140752589652175),(442,932341889620869256),(443,572025880273846364),(445,41211057931424777338605022999437705350),(446,252559716987521837670137520149),(452,378315014492176388),(457,8043721778971679006760),(460,554659404659050865896937603208),(467,14020088513048997437500),(468,572025880273846332),(474,75566055071188231870718099),(475,572013783833526319),(477,1040449725516685447),(479,4650222659586080175619220846754989846456549448),(481,32038969419713175794016260),(487,9445881518899636977883),(488,8302039254097997709509),(491,13577848597621748121680),(493,76775866388575340004491462),(496,1108007568553976006),(498,69827109380190),(499,1135034664614502596),(501,122060220711062),(504,1013428127551529110),(508,1531276106215890964),(511,138552828133500),(512,121508518387858),(513,1040449724912705683),(514,9445881521099935301838),(516,117661972979867),(517,1153058410314768537),(520,1121495822816559236),(523,9334881263145278742681),(558,1148544913002610895),(559,77380661420849021262217422),(560,9445881518899636953303),(572,13577362136837067915312),(573,1139547610023633084),(575,76774648804344395706376245),(584,572024230268166185),(586,1013422626637512837),(587,202317522141225),(588,69825901346857),(589,1612459098283761705),(590,136905171460222),(591,8744644003431160627348),(594,1071984270166769830),(596,99517144965267),(609,66527634972710),(614,20804984885),(615,12544200348022356475909),(616,1657368647431487533),(621,1639378441399271468),(624,9445854489604620198089),(625,138554371571884),(633,563016480049291317),(634,311994441502579288907440308268),(638,1144045711421718729),(639,14094969866804347396144),(640,139654017433774),(641,1013427028241186973),(643,207266465685557),(644,990887036851560596),(645,572024230268166182),(656,1945622115810689074),(661,1315079681447600137),(680,544961945942654984),(681,227054990180374),(684,1148554809748234424),(685,1153058410314539060),(693,7416298266895443984530),(712,16913473660),(713,202316515500080),(718,1697926886695206991),(722,1148557008301686999),(723,1148549312122708154),(726,140202431144086),(727,7933005276385547272324),(728,1153061708313116862),(739,1751936540138848260),(740,3481897),(741,1787965337157812228),(743,1751958533056086060),(744,4685896366076104933396),(745,9298280533713791295624),(746,13909408032113662918716),(747,8560226109434912448583),(748,968384433152762009),(749,628947897455209185316324098216),(750,1769972931565568044),(751,3547445),(752,8120606758),(753,309517049787010546424902369284),(754,64987621964039615572770950),(756,3252517),(758,3350821),(760,9445872497402972487837),(761,7895967656007152246870),(764,3449129),(765,3800421132487279058966),(766,22065479058408467467649032),(767,3547433),(768,15237560077027937501207),(769,14352044320389790793794),(770,1783483730447679532),(771,14499618272979467206722),(772,1819512527466643500),(773,1842030525603495980),(774,1044950026273980580),(776,32988905996308),(777,1108003719121936531),(778,8043748802220925706402),(779,20804984870),(780,1333157302144147492),(781,70427788251386837885952148),(783,968391031363133587),(786,224857241894961),(787,14942340130748496445506),(788,26643054691),(789,981897982155833478),(790,1148557008301646014),(795,3547457),(796,16913375373),(797,9445881507354227957967),(798,140204444156028),(799,9482761497894420971673),(801,3252551),(802,9445872500151751557277),(803,3481929),(804,3514697),(805,27381252195),(806,1396172512890789910),(807,14610298737421724516418),(808,1878068121400131634),(809,756685010740740136),(810,175930249486377),(811,162730472685604),(812,1062973771169046661),(813,10920801280799883444231),(814,3481969),(815,74357498236005667501834391),(816,117661972496505),(818,1144031967324389497),(819,1040455223410835663),(820,77380661434359819607441570),(821,846763051743076492),(822,1612356293946564678),(823,6936813527567078408332),(824,139103053611080),(825,1711436585126035507),(827,549710364621833915466157006871),(828,117661972529273),(829,1143994578694602878),(830,963850593599782998),(831,117111143178387),(833,2535563671855448907461402672087084),(835,114856513035435668136493116),(836,3481959),(837,27649343536),(839,37480722203628425615786028),(841,1008924524299870340),(842,8120664105),(843,1153061707440578761),(845,1035945576267456614),(847,9187523500931043066009),(848,16912916604),(849,1860104853671370855),(850,1860053722890649650),(851,123709353992340),(852,113811198795911),(853,3800421132488621236246),(856,139103255052409),(857,1139534415078768788),(861,138548934582325),(862,51177427936563469212387987540404125700),(864,68009936495049693761577108),(865,1117012568181407864),(866,3547447),(868,3137857),(869,20804460594),(877,71780786478922563354044984573366018054),(881,1040471),(892,563016480049553468),(893,1148554809278390473),(896,1040455772226748549),(897,1148541615004549255),(904,8301958174457539494028),(908,1139534415213011092),(913,262463237744544753136515039236),(919,572025876179755028),(925,1013430326977274009),(926,1153045214430601361),(927,9445872506202488275101),(928,66524480446484),(929,1612398075388420194),(930,1720545490481561622),(931,9408979014756534509774),(932,9445881522749001416890),(933,1153060607123661005),(935,1148538315932745878),(937,15053034108739421585474),(938,15089999660526044921902),(939,7785431311701242953865),(940,841887481435206282696890613797),(943,1148557009912176828),(944,1157565308813115616),(945,707149264204210309),(946,1040449725516660871),(947,1013422626637553797),(956,208915598762037),(960,139102583947420),(961,1013431426018943109),(968,47834460635186),(972,1697979119738609705),(973,959353042561581192),(979,841831266642862133021270769670),(980,140752589668557),(981,116561655931021),(982,83571340443700),(983,20805214230),(984,792713258406576209),(986,1116972980930379896),(987,1013431976244936861),(988,9187325324955051303045),(989,1148541614467727495),(995,9372081032905092726991),(996,968384433152532615),(1004,14021182889409796218953),(1011,24696938537),(1017,1333091880732368901),(1022,227056332455986),(1027,210015244501039),(1029,140204444491977),(1035,61150492008485436597378991848226627592),(1036,210015244755038),(1037,1540282755446382614),(1038,584376010969011970168549965992),(1041,74959046177398833338679416),(1042,139654017376430),(1043,1148536116574019782),(1044,3383639),(1046,3383607),(1047,3416445),(1048,74357719601440902301991080),(1049,1071984270166614182),(1050,210015244730471),(1051,65894242622850079749456006),(1052,1153061708313116883),(1053,170431214952489),(1054,8117549263472565567628),(1055,9335160511064878801074),(1056,227057674731542),(1057,188574767759382),(1058,59244043621148172366184581),(1059,138003474981012),(1061,20804182038),(1062,20804460597),(1063,9298176938828740665508),(1064,1148539965200285846),(1065,3383679),(1066,9335178530960543686844),(1067,93098061247583763556368388),(1068,8523538517),(1069,968391031363379333),(1070,1148557009912430812),(1071,1657417032050524268),(1072,1153060609405583580),(1073,139102583947416),(1074,990909030104211609),(1075,1013393487498772552),(1077,3121473),(1078,981897982156013608),(1079,833250051756556328),(1080,1148554809278136489),(1081,20737073190),(1082,3416405),(1083,1013429776953188485),(1084,127008023060646),(1087,7933005284632488460420),(1088,136905707946153),(1089,9187514494832574906515),(1090,9408852905719019782279),(1091,120410550632592),(1092,74357498236005668240351430),(1093,833251703239147560),(1094,84122639433780),(1095,1139528367697362984),(1096,169328347742228),(1097,136905774579798),(1098,1139547059529613432),(1099,4259959623264132828141235164733829304862326828),(1100,262470492037476332793191841836),(1101,140754200223928),(1102,2535563671855448907461402873413676),(1103,120960574529683),(1104,24696938544),(1106,66524010545172),(1107,120960709206164),(1108,1008892638462648454),(1109,139102516387987),(1110,1044947826982305928),(1111,3416373),(1112,1121523314298577031),(1113,1013431426018943123),(1114,3449209),(1115,2629753),(1116,544989986912116756),(1117,7859245309593845407878),(1118,8302030245798761267240),(1119,3383655),(1120,1139534415481462938),(1121,1531270607113969684),(1122,140204444491960),(1124,846777897163325574),(1125,9445872513899069612189),(1126,77078356160943125211398301),(1129,1121523864993964185),(1130,117112082866324),(1131,905307647808536721),(1132,127558516768877),(1133,1139547610023633044),(1135,69827377815605),(1136,127558517137613),(1137,905324690708570245),(1138,9408947487359716966578),(1141,680113371110629461),(1142,11363757328498919055401),(1143,139104932913377),(1144,9445881522749001547998),(1145,572024229193990182),(1147,631425591586668718407550746814),(1148,4575283464424686731308),(1149,95668719894569),(1151,1139514621721690274),(1153,169328817643556),(1154,1139538264241840329),(1155,1139538264241840292),(1156,9335160511064274591891),(1157,20804182054),(1158,1139514621251829917),(1159,9076811512392852299977),(1162,1153045214095073481),(1163,3514711),(1164,8117414155484079988869),(1166,1711437685778645084),(1168,1711437685778513980),(1169,140754200363239),(1170,124804368728071),(1171,9335034403677772824780),(1172,208915598884909),(1175,1860055372158091323),(1176,851279847053607069),(1177,234199826416320516),(1178,207266465431590),(1179,74959193782879369118662776),(1180,65894242622850078675615876),(1181,122608030015634),(1182,12545182136590219395092),(1183,7674620246167789863048),(1185,1044959372659425413),(1187,1720444884832018526),(1190,120960574963913),(1191,7674552683927042113669),(1193,981897982156251301),(1195,1139547611433074913),(1201,1121531562716209305),(1202,8781690632659889864870),(1203,202326045212720),(1205,118211795779732),(1206,1878068121400131637),(1207,136904701427878),(1208,631419243840446821342454792354),(1210,1108009218089869510),(1214,20804460582),(1217,20804460563),(1219,572025879065493552),(1220,226506777952304),(1221,210015244755031),(1225,1153045214363574429),(1228,16711999672),(1230,563017031751532604),(1233,8120885298),(1236,69827377963102),(1238,20804231206),(1239,69827377684565),(1241,9076843046387410083975),(1242,9408979023553500029150),(1243,959382182505652377),(1244,1108016365720617126),(1246,1022420481855627428),(1247,1022418282630906004),(1249,968391031027835033),(1250,1013430327111630998),(1251,1148541614467629206),(1252,3800421137436624887830),(1253,9150490368207477612664),(1255,8560329696077853819015),(1256,14362534021),(1257,8486484173537817460935),(1261,210015244755054),(1262,138004548583588),(1263,544961945942671368),(1264,1153058408100176025),(1266,202317387923497),(1268,170428396429350),(1269,1148536116574019785),(1270,20804755494),(1272,1531345375045763092),(1273,1139509671972618327),(1274,1153045214095073425),(1275,1153060607929049303),(1277,208915598639163),(1278,9408965508355497582782),(1279,1720444884831576111),(1283,9408884439714182652111),(1284,76170886807767536089759877),(1285,13208332681420103868489),(1287,210015244501051),(1288,130857387614409),(1289,2576175536713622981926657091674158),(1290,108312969494662),(1293,210015244632123),(1294,9335169523762027266236),(1296,1531274456948449348),(1297,37782953658532082238308398),(1298,76473265944715673285705885),(1301,10920747237604623458342),(1302,1121523315238314152),(1303,1130504673687797908),(1304,1139547610023633080),(1305,117110136283270),(1306,32988905996310),(1307,7859209291242790887558),(1308,1040453574143320214),(1310,74357498236005667501834374),(1311,1044949476249747589),(1313,24092491814),(1314,8523395679379461947524),(1316,8117490733720443977873),(1319,9408852908469007302810),(1320,170431214927919),(1321,122060220711091),(1324,140202431144134),(1325,936859236700323973),(1328,1711436586065690677),(1331,1387190602873348146),(1333,905324690440093841),(1336,138554371571901),(1337,1139534415078654100),(1338,990910129816969369),(1340,828746454008995973),(1341,828748653367795845),(1343,136905708085432),(1344,124255820685381),(1345,56494725391956002173115378825762603014),(1346,50780529785106249844572200),(1347,210015244574814),(1349,101165338624135),(1350,135805256892580),(1351,6789217068524472270909),(1353,1044959371854258309),(1355,4612240021110173220910),(1356,6198813158030546354216),(1357,127558852313197),(1358,136905037242564),(1359,1108003720128938134),(1360,120960574890132),(1361,1013429776953188487),(1362,175930249486384),(1363,120960709206212),(1365,8120942679),(1366,69827377963118),(1367,828761847507329157),(1368,544986138151632964),(1370,8120582166),(1371,8120606742),(1372,118211795820692),(1373,169328817643540),(1375,1878051627853299780),(1377,83573018247301),(1378,117111478493331),(1379,140754200477897),(1380,1139547610023706844),(1381,6896326306411165735022234807320596),(1383,17181909223),(1384,936859236700463237),(1385,10134429749),(1386,9076798001593969483829),(1388,1013429776952729733),(1389,9408884439714182586569),(1390,68010121075103512023670824),(1391,3539065),(1393,609136020754357694537387278470),(1395,21475328041),(1396,9335178530960543547549),(1397,1315111018065862660),(1401,463918595878305799),(1402,8117414155484080029829),(1403,139103322218580),(1404,572025879065493545),(1406,1108003719927685270),(1407,968375087102369939),(1408,9187325324955051303060),(1409,1153060607928934588),(1414,8255381526),(1415,140204713124072),(1416,140204444549345),(1417,21476384809),(1418,1108007568553951367),(1419,120960709206217),(1420,1121518367436087431),(1421,990910129817165977),(1422,628947897455209185317934907527),(1423,13577943186409672802365),(1425,74659729605326637284892836),(1427,1108007568822427783),(1428,1108007568822427798),(1432,27717001303),(1435,1139527817807241369),(1436,1139528917520195737),(1437,463918596079820850),(1439,1387141674538803220),(1440,689133216293068933),(1441,1148557009912447198),(1443,1148557009039925468),(1444,1148557009039925461),(1446,9445872506202152755387),(1453,8301958157414907936913),(1454,139654017433777),(1455,138554371514557),(1457,9335178530961348853917),(1458,8707908162161353261224),(1459,9150598491985956544632),(1460,9150292209824074612856),(1461,119860593524888),(1462,1035947774888738918),(1463,66526762426390),(1464,6491133664182224201560955526725638),(1465,34714098371530974360876913147404806476809793323014),(1466,59243416400319521383055493),(1467,16040902799),(1468,138551150149807),(1469,3557138452),(1470,14094443003379419758719),(1472,9408852905719624155286),(1473,549710364806472495737670254724),(1474,122060220211335),(1475,1040455223679312073),(1477,8120582182),(1478,1720444884764966934),(1479,1139547610023649464),(1482,9335065929424987136153),(1483,950360688592978068),(1486,1153058408234393753),(1487,572024229797994543),(1488,119861063303365),(1491,990911779084812436),(1494,6247145584145743035067464222392326),(1496,123159933731020),(1497,1400689310483406886),(1499,107764153352301),(1500,1067474069576982676),(1501,999917325045104775),(1502,117112150016197),(1504,170427859460137),(1506,210015244730415),(1508,572017632728227881),(1509,1531292598890307652),(1510,9408852910117872058565),(1511,1711436585126035509),(1512,169334790332452),(1514,68723033841702),(1516,74962108715261972272677032),(1518,101165338615944),(1519,11275468849),(1520,210015244755047),(1521,1333122117772058632),(1522,136903627710648),(1524,136354474942517),(1526,572025880273854545),(1527,8523817047),(1528,12544168821175697440773),(1529,68010268698596799529156752),(1533,60150036978056947540492422),(1535,1139534415213011140),(1539,175933739737141),(1544,97318457409577),(1545,1319612968828518444),(1546,1711436585126027349),(1547,68727597342740),(1548,1112492474403037348),(1551,20871348265),(1552,1013431976714641553),(1554,7859159753297432559769),(1556,14647012054643396198404),(1561,202318663221295),(1563,9150598490336890331256),(1564,1720444885033345118),(1565,1076480171736342663),(1566,21475328045),(1567,21475860525),(1568,633902378470167534939766292628),(1569,9076843046387410321519),(1570,262474118076930293647676858374),(1572,1477232909882040388),(1574,1720571878760570950),(1576,76170886942895869164757156),(1578,202317387915312),(1580,1148557008704381135),(1581,1144053409076641879),(1582,76170886942901916948562052),(1583,9408956494009484279928),(1584,65894131933376791251583111),(1587,6789090944640732332085),(1588,74961702832839809687953528),(1589,1072076023511010966559896256518),(1595,169337475473461),(1599,1067481219557138580),(1600,76775866388575340004229286),(1601,74357498236005667501834387),(1605,262463237855265752722788368388),(1606,1564845),(1607,1153060609606656157),(1609,37480722203630075017445420),(1611,1540401503775940681),(1613,959381083329470617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56c11d871118b9 0x11dc54e84850f56 0x6b42ed418b895a 0x14ec1b5818b046e) (w 0x1420c5c4ad08ee 0x11dc29d8831104a 0x101c2344051895a 0xb04188812b16d6)) (q (w 0x104454e82e91166 0x22c411b80c9147a 0x62c5498051035a 0x12b423b80090a76) (w 0x1c2c09d859b1332 0x1bdc13e804104e6 0x12b438581bb0e2a 0x624030893e80a3))) (q (q (w 0x55c3d582cf0692 0x2a6c54e814502b6 0x1bf410584ad09aa 0x1b5c31985f90012) (w 0x158c272849c8317 0x19740c5858310be 0x243188635105e 0x1bf4105813b0542)) (q (w 0x240c787150012 0x2b9c598862e8277 0xc04516870910ce 0x1bf42a280510276) (w 0x932028c70b0012 0x4ee05982490786 0x14638588ef00a1 0x8ac0a289670909)))) (q (q (q (w 0x18c431a88af0cba 0x13942c88aa504fa 0x11dc256849d161e 0x266412a8041042e) (w 0x62e2cd87730416 0x187420982b7157d 0x63e1d0884d05b2 0x62e004818b00a1)) (q (w 0x6ee0c5857903dd 0x1020bfc21702fd 0x7be29d8963109a 0x11dc24284d5102d) (w 0x4fc11781450302 0x11c3028b390fa6 0x212c4858bc10e56 0x10410b827504f6))) (q (q (w 0x14ec0f787e111a6 0x17fc36287f10166 0x82c368865d0bbe 0x6063b984ad0daa) (w 0xac4113805b0cbd 0x4bc5dc80350116 0x14b42988ae906a2 0x10d444f8b3707a6)) (q (w 0x1f4c256872b01a6 0xd6139853b028e 0x6c4108803b127d 0x10dc0938bb10802) (w 0x1bac48c80830846 0x3fc080869301ee 0x16240188a9c8077 0x22e0678af5020e))))) (q (q (q (q (w 0xe1c30982d10611 0x19c3e18337056e 0x14ec03086eb00f6 0x14c458e41018fc2) (w 0x41c454876505f2 0x13bc27688990202 0x10f42d085a30ad2 0x1f4c01d808b148a)) (q (w 0x9d413d872b1672 0x258c491855d0082 0x9cc3f880b30a76 0xa401a87e10302) (w 0xee25686210c8e 0x92402082150f71 0x22e07486931096 0x1374594800d1489))) (q (q (w 0x6b42d18b65087a 0x128c64082f309ca 0x242c0af847712de 0x22c25689630082) (w 0x60401a87e10076 0xd6014853b04e6 0xb2c5d884dd1539 0x22c1798b29148a)) (q (w 0x155c020835d0132 0x12b423b853b11a6 0x57c62185a28077 0x14ec4b18c5a8117) (w 0x22c4854099895a 0x234c01d8041087a 0x11dc25680990fc2 0x214c41680290a76)))) (q (q (q (w 0xd410582a10c5e 0x62c0dd85910ee6 0xd6028800b0012 0x4c00b8337124d) (w 0xee2158427001a 0x2912014c2ab0051 0x5945b9408b81e2 0x20642cf890b09da)) (q (w 0x28c262882d115e 0x18bc31886c70daa 0x19540bf8a3506aa 0x85c2b180b30416) (w 0x18fa04cc27d0e5e 0x12b4567848503aa 0x161426a840f08ee 0x10413e856314c2))) (q (q (w 0xdf2078c59104aa 0x212c485822b178a 0x1afc36285df10a6 0x2dc04c80f10d8e) (w 0x10410b827d0e5e 0x12342b1899904aa 0xd447785910166 0xd4014800900a2)) (q (w 0xa62f280408013 0xd604580f71489 0x273a028c3ad068d 0x2c04020408b9366) (w 0x3c6069871c8133 0x3445578a8b066d 0x19a2080c25515fe 0x40402041818b6e)))))) (q (q (q (q (q (w 0x62e43b8a3e8203 0x2d7428081f90135 0xe2c55188368377 0x26cc18d41d58722) (w 0x3449c41ef85e2 0x13c02c80be83f3 0x14d41e4849e817f 0x896009862a8423)) (q (w 0x89e21688b3083a 0x27d4112c0170449 0x23c2117c73d1326 0x7e211bc4f708b6) (w 0x136433941f98026 0xbd211dc2490276 0x1d3442e866909ba 0x10dc112426b8b7a))) (q (q (w 0x10c411242ab8846 0x77c64042d9883e 0xb8e246815f188a 0x1cba174c3910449) (w 0xe5423642f784fa 0xdc422882248613 0x89a188c73d08d6 0x5a62dd81690d2e)) (q (w 0x227a129c2530081 0x59c32b43378852 0x1dcc588877e8687 0xd5629e8974868f) (w 0x85c0048b3b0ee9 0x2441a877486af 0x1b4c0a385910ac6 0x1dfc07483df122e)))) (q (q (q (w 0x21bc06888c50212 0xe842a283570082 0xd5e004877505ae 0x16f43b9435d8e3a) (w 0x31321bec77d06d7 0xf3a1c8c6d50d1a 0xf26004853908a2 0x1021e7c36d0ed9)) (q (w 0x2e8455343d993c2 0x23c2200c2d907bf 0x150422d882706f2 0x10460698ba6880f) (w 0xefa20ac0d311a9 0xefe1d0882f10ea 0x1dc220fc33910d9 0x10de3b784238096))) (q (q (w 0x2b72199c04b0665 0x34c164846900a2 0x1c7437e81af0852 0x1bf223ac7730dba) (w 0x214c3a2449d81f2 0x127e35c86ad0d8a 0x3c445384290e39 0xda434187a6895b)) (q (w 0x2aec40c81e704f2 0x177c43a88531216 0x1ae435786ad0d8a 0x12ce2a58aad0396) (w 0x1c072825b0f91 0x2a6437e400f801e 0x26bc3b8871d001e 0x3e11483b90a8a))))) (q (q (q (q (w 0x39600488df0ee9 0x1bf2007c00f0ef6 0x394020871d01a2 0x1dbc07886fc81cb) (w 0x7ee0fd8040896b 0x1db425980e50ef5 0x2a64020803f001e 0x12d438e86fd01a2)) (q (w 0x3e05b87770ed2 0x2dc0688c170081 0x12ce38e80e58ef6 0x271c23787a913a5) (w 0x2422a85bb110a 0x1dc43b980f90b5a 0x2a64020827d0536 0x2dc259871d01a2))) (q (q (w 0x3e37e800f0efe 0x102a06fc0df0081 0x3dc542429b8b76 0x102e084810f1516) (w 0xb2621982c907a5 0x38a068c0d10081 0x102071c32f08b2 0x27fc28842238446)) (q (w 0x7940f4446f89de 0x7a6145804083cb 0x10212ac2550081 0x904020423d847a) (w 0x8fe11f80408483 0x10206cc0d90081 0x91402042438486 0x36e06d8040848b)))) (q (q (q (w 0x102062c0c50081 0x35402040cd819a 0x8e611c804081ab 0x102070c0e10081) (w 0x544020425184a2 0x8ce119804082a3 0x10211ac2350081 0xa1402042218442)) (q (w 0x54e0a98040850b 0x1020abc1570081 0x8a412c415b82b6 0x96e114825a84b3) (w 0xa520aec22902b9 0xa3c020428b8452 0xa564328040851f 0x102259c5d30081))) (q (q (w 0x8a413744b59262 0x13264b1804084df 0x102269c9b70081 0xa3402044fb9386) (w 0x140647f8040851b 0x10229dc9bd0081 0x232c0204571937e 0x160e5ce80408aef)) (q (w 0x2de22c4cb950081 0x216c02045b38452 0x174e58d80408b9b 0x102254c4a90081) (w 0x2abc02045db8d3e 0x17e651b80408bcb 0x102315cc190081 0x310402046339646))))))) (q (q (q (q (q (q (w 0x105e20b80408c7f 0x27ca133c22904cd 0x196402046478452 0x196654780408caf) (w 0x10219ac2290669 0x3094020466391a6 0xce11480328ce7 0x10230dc61b0081)) (q (w 0x2114020467f8cfe 0xab615680408d03 0x20720a0c1410081 0x28cc02046978452) (w 0x32606480408d3b 0x75a34fc8c90081 0x1cec02041d78452 0xa0614080408da7))) (q (q (w 0x102152c2a50081 0x2e5c02046df945e 0x1a8635080408dc3 0xd822ecc5d90081) (w 0x5dc02042298452 0x846108804082ef 0x1f52020c29b0081 0x1c0214dc7db0012)) (q (w 0x214c27f436188ee 0x13fe35a865d0d5a 0x1bbe05d81491149 0x10ce21084330449) (w 0x14fc2da87610b61 0x15d411085368b63 0xba61c582e88aeb 0xa1611082850485)))) (q (q (q (w 0x2d9c4c98c6908e1 0x14c446a46ff922a 0xc7c02985f9055a 0x1d5218bc67f062e) (w 0x5e42da467f84ee 0x2b6c27b84b712ca 0xfa4298852d07d6 0x120bcc2ed0a86)) (q (w 0x2baa32dc7230cb6 0x4a26cc4d91826 0x1c0617783f1138a 0x106400b861f07e1) (w 0xb200bcb17084a 0xb0c46a8319170a 0xba430a84530756 0x109420c800b044a))) (q (q (w 0x185200bc017162e 0xa0a016c41b0856 0x10ae45f82470a3a 0x2e8217dc14705f5) (w 0xeac5ff8afd0252 0x1c4627e8a108c3f 0x18ea38dc5290481 0x19d4226463b88aa)) (q (w 0x19e4398444d8c0e 0x1c7e27685e28ceb 0x92a098c1310491 0x3112125c16501de) (w 0x177c1b38c6b04f6 0xaf64e882bc8e43 0x9f4394873f0fd5 0x290c0d9472f84e6))))) (q (q (q (q (w 0x139c28587378a32 0x1f8c0b388c50fda 0x139c5d9450b8012 0x10bc394473b9216) (w 0x1cec3f6889304d6 0x243f1877102ce 0x20b4317865484d7 0x243f1873b9076)) (q (w 0x142c12a826b0fd6 0x139c248426b8ee2 0x9ae13587e88923 0x237c25485f30965) (w 0x15742de85250fd6 0x21c425d87ed0abe 0x243f1826b04ae 0x2f22135c7e10fd2))) (q (q (w 0x2a2c34f44b389ce 0x79e0f385e08a17 0x42a2c7c58f09c5 0x92437480e900ce) (w 0x56c10a82230cfa 0x1ae43628245047e 0x1ca22f0c26b0a96 0x9cc2f0867d81a2)) (q (w 0x1cf6068810e8bc3 0x12a42f9867d0209 0x6740fe81b88cfb 0x17cc33e80fd00b2) (w 0x178413581530952 0x2b9c45b826a81fb 0x3f62f080fd0ee2 0x56424481dd0079)))) (q (q (q (w 0xabc12d82bc82b3 0xc6418f84b905d6 0x2b143ab8c9b0586 0x90a0dcc00b0756) (w 0x6e40ad86570b1e 0x22ec1578aa102b2 0x14c429a832505d6 0x2b1400587570632)) (q (w 0x36408341598586 0xeac0ac82ff00b6 0xb0c18c831f095e 0x6e6562800b0eae) (w 0xbfc02d825b0219 0x12e425781590372 0xb0c64d831f0632 0x2b1400587570756))) (q (q (w 0x7e41c686ea80b7 0x2c02d81d50696 0xb0c1988ac5075a 0xeb4005805b03aa) (w 0x139c189405b958a 0x10945518c6082b3 0x1b44a682c3057e 0x16c1628ac50032)) (q (w 0x16c20a872b00db 0x6e621386b080b7 0x7561d783ad03f1 0x620eec82f0d0d) (w 0x33655c85cd019a 0x161c2c285050cd9 0x1161d5804483f3 0x1dfa157c4ad0df9)))))) (q (q (q (q (q (w 0x1c743db84571316 0xccc2a486ad10a6 0x1b741c782af0ee2 0xd240ea83cc857b) (w 0x1bf445e80f107a6 0x2f342df40f1857a 0x1bf40d7847108d2 0xaf445e80490a8a)) (q (w 0x1c7407882af0ee2 0x7560ab824281e3 0x1002078c0f10ee5 0xabc3b942bd880e) (w 0xb161748466855f 0x1bf20c0c5390301 0x31dc12a42eb80b6 0x177c51888db08f6))) (q (q (w 0xb5c3bf83910ee6 0xabc3b882eb0eda 0x3c43bd80090eea 0x11ec069826685ff) (w 0x16dc29c800911b6 0xbfc2db83d90ee6 0xbfe37e80f10ef6 0x5b4362898318d5)) (q (w 0x85c40c88f30daa 0x158c37e83d904fa 0x243ba87690efe 0xabc3b880f10ef6) (w 0xbfc3be8475087a 0x2e8400783d28627 0xc4c22b8451117a 0xbfc3b9877d08ea)))) (q (q (q (w 0x1dfc17583ce801f 0x10f43b9800f0b76 0x1dd4157877108ea 0x3e078877b0012) (w 0x1bf4078c8df0201 0x151c3b8877b0dba 0x1b3c45a876d06da 0x2f7a157cc390e3a)) (q (w 0x261c43780d114d6 0x1c742a286fd11be 0x34428542af855e 0x1c7413e86fd10de) (w 0x1dec15782eb84e6 0x30e436788b50a92 0xbfe13a8b3e855f 0x82428781cd0541))) (q (q (w 0x13541b58598839b 0x143a189c2730efa 0x1c7214fc313053e 0x2f7c3b985bd045e) (w 0x1dc43be829f0542 0x18dc007876f05f6 0x2a1c36a86d10cba 0xabc1f2877b09ce)) (q (w 0x150422a8668853f 0x1ce444782af8b72 0xa244364313801e 0x1184233836f08be) (w 0x1234144c4550a82 0x38c1ac886c8663 0xcce22a85411842 0x14c43dd802107d1))))) (q (q (q (q (w 0x39c23484c111c2 0x1be2010c4550a82 0x1c721a5c8990d06 0x1dcc19885bb0042) (w 0x86246829f0efe 0x123401083330db9 0x863b9829f0efe 0x1dbc025835d0ef5)) (q (w 0x2b1c3b686fd001e 0x1dec198c5390b76 0x1dcc01087710096 0x3c3b7829f0efe) (w 0x20c06d812e8043 0x212c0ad8b7481b7 0xc1c15a871d01ca 0x29642d682d101d2))) (q (q (w 0xd4234806f15b2 0x1ce440c877f08aa 0x1ab442986b90d8a 0x1adc3b984370c92) (w 0x1dd4004877b0a8e 0x1bf4007876d0042 0xe0c22a846881cb 0x214c40c80e50efe)) (q (w 0x10dc2a387730d5a 0x843ba80090ef6 0x240a072c6dd001e 0x107c30341c38386) (w 0x4a425585ef05e6 0x1394276815f02de 0x24d407480470ad2 0x210440385a10b46)))) (q (q (q (w 0x1ddc3b983130efe 0x10dc2a184770ed2 0x3c2a386ad10a6 0x843ba80090ef6) (w 0x1dea072c0e50efa 0x3c3b780090846 0xba40458a3c82df 0x150c2578477170e)) (q (w 0x150c641429f85da 0xbc306839c8667 0x28fc18d839306e6 0x30ec045435d858e) (w 0xccc1ae865303de 0x28442a184af08ee 0x1dca199c29f05da 0x1dd4072816f053e))) (q (q (w 0x197c1f940218042 0x150c23b843d0762 0x8419982ed095e 0x5be1c2850c81cb) (w 0xd44ba8ad908d1 0x8421e87390dfa 0x8cc48c429f8a86 0x103429b8575022e)) (q (w 0x2b642f283b10ae6 0x1dcc185803508d2 0x11dc010843d0e72 0x1bf436e877f0a86) (w 0xbe454c840a822f 0x1b743b986fd053e 0x2408b825b0e3a 0x10c282830c822f)))))))) (q (q (q (q (q (q (q (w 0x50c4948c45112e 0x50401a86fc8087 0xbcc021877d107e 0x8740af84ab05a2) (w 0x2f142728369042a 0x212c5868249049a 0x1ce43bb80e9171a 0x1234010843d0ed2)) (q (w 0x1ae4362854308ee 0x214c357882f10ea 0x197435b86490d5a 0x3943b6854f0d6a) (w 0x1dec08b800f0ede 0x5045c140438012 0x20fc25582f905e6 0x934272821502be))) (q (q (w 0x1ce45c6884b0492 0x150c23b8021087a 0x1ab442986b90d8a 0x243bd80e50a9e) (w 0x50214fc1170086 0xfac522812905e6 0x8421e87390ee6 0x10e021854308ee)) (q (w 0x13542b08b630b85 0x77c6198bc50be2 0x166c635872104e6 0x1a4426d8c328253) (w 0x17b413a8c45056e 0x215c3a08b7b078a 0x4a400180a3074a 0x242c10b80470e3a)))) (q (q (q (w 0x1ddc3be829f0086 0x1b1424687690e72 0x1abc43a86b90bbe 0x1ad432e86ad10a6) (w 0x1dbc072876d0a9e 0x45c004877b001e 0x1dbc3b48777023e 0x243bd8117001e)) (q (w 0x71c0fb85108007 0x151c35a865d09ce 0x741d280108087 0xf1c1e0830f060e) (w 0x23e43a982b7070e 0x288c02186050c16 0x21d421e87690eee 0x151c35b86490d5e))) (q (q (w 0x2262008c00f0ede 0x442868387011a 0x1dcc27387690eee 0x110c2a386b50cba) (w 0xc3ba877b0042 0xbf2008c0210896 0x7629e83550566 0x16f40ec8add08cd)) (q (w 0x288c44c877d0672 0x143436e81c70886 0x10f43b487770a22 0x2b243be40438ee6) (w 0x23634c885317c2 0x112c04681f70085 0x8421e87730022 0x46001877509ce))))) (q (q (q (q (w 0xe541c7801d10d9 0x151c3bd86dd08d2 0xc0450d86cf116a 0x10f43b9877509ce) (w 0x11bc0f081b28087 0x1ab442988bf09ce 0x7da072c6b50cba 0x45e0108773087a)) (q (w 0x1dec04682030a21 0x1dcc08b80e50a8e 0x10f427380430022 0x4600187750042) (w 0x10e001811d0ee9 0x236221844b0645 0x177428a8641033d 0x30ca08bca1b0b3e))) (q (q (w 0x73408b80e51926 0x214c45f86b90c6e 0x139c35a865d0d5a 0x152402184430896) (w 0xf5401087690eee 0x10e00880030eea 0x1bf2072c0f70df9 0x1dd41be88df10de)) (q (w 0x1db45638be50006 0x10c3bd853d0022 0x10e25c83468023 0x502094c3930db9) (w 0x1bf20a0c4dd0d2e 0x5042e2871d0ece 0x14c4173861508be 0x10c39c8129058e)))) (q (q (q (w 0x1dfc2a0852d0762 0x8421e80030022 0xc6403a86fc8283 0xec416381290282) (w 0xbbc24e83ea8253 0x1ce41d981290562 0x2ad2094c021087a 0x10340918243042a)) (q (w 0x1a04044886d0ae6 0xb1c010843d02b6 0x3a44f580cf156e 0x2144072865300ea) (w 0x8421e8541162a 0x4a4008877f0dfa 0x22610a824280eb 0x1dea03ac0750e39))) (q (q (w 0x10e00880750086 0x1df42c084d517b1 0x443bf87730626 0x151c357882f0a8a) (w 0xf5a03ac0430006 0x19742a2835f0982 0x22fc24784730d6a 0xad41b183690d5a)) (q (w 0x151c35b86491892 0x1db400187750042 0x16ec14440e58086 0x1dcc008877f0006) (w 0x2f418589248247 0x56c32880a50dfa 0x135403a848b08e6 0x305414b82b50572)))))) (q (q (q (q (q (w 0xfdc1fd83f91442 0x13040a1844d0746 0x3943578875105e 0x1df4091877b0a8e) (w 0x10c3b687730626 0xf5400180110efe 0x3c3b787690eee 0x1dbc21180038042)) (q (w 0xcc43b84011801e 0xc008877b0ee6 0x44224877e8023 0xe01080030ee2) (w 0x46004832f0039 0x1dbc3b48777023d 0x3c436e401d801e 0x743bd80090eea))) (q (q (w 0x1c74001842f0efa 0x12c1ab877a803b 0x90a010c00f0ede 0x96c52984b502b6) (w 0x253c205805d0122 0x194c54c87390dba 0x1194229811b0616 0x1074436863b0b76)) (q (w 0x743bf8003085a 0x1db438e80210ee2 0xdec0f983808087 0xbcc50384f70956) (w 0x16ec232804308ee 0x46c3bf85410c76 0x843b88453003a 0x10b420e886d0eda)))) (q (q (q (w 0x7637e80030e3a 0x8648580471095 0x198a00ec01d0ee5 0xbac49040438972) (w 0x103c4a386cd105e 0x158c00487750006 0x1dec00e84b9068e 0x3c3b782fb0096)) (q (w 0x1d61df82fa80bb 0x103c03a86cd1069 0xbec2b183010006 0x111421f80090eea) (w 0x7425c834700ba 0x3c3b7804b0ef6 0x12e429e8956801f 0x10b420e886c80bb))) (q (q (w 0x194a03ac7730006 0xe2c1f880f715a2 0x10b420e80750c2a 0x1dc437e81190e3a) (w 0xc00e8773001e 0xc9c16240038e72 0xea007c4550b72 0x12cc386401d8836)) (q (w 0x2304137883e8077 0x1b0c0048b6c80eb 0x39622786c2814b 0x1822078c4dd0449) (w 0x92208fc0b30cb6 0x2dc2051c2170146 0x1ed2091c0b3042e 0x254001807100d2))))) (q (q (q (q (w 0x73a094c1fd0416 0x50627388bf10a6 0x30820cfc2bb07d5 0x1c2c113870508aa) (w 0x1b5c44c835b070a 0xb74287850d0406 0xe9a0d9c70f0166 0x11c49941c78aca)) (q (w 0x146428b8247078a 0x1ae4362849f0b3e 0x1ab442986af10ea 0x1f7c0a387ec808f) (w 0x78642c87e8839f 0x1ba20f9c2ed050d 0xa0fbc6e7028e 0x9ac384415382a6))) (q (q (w 0x152a144c54504df 0x69c00142978baa 0xd441a68318834f 0xade29a823e853f) (w 0xb1606282230481 0xb7607b80f90f69 0x42c02982b707dd 0x2204001405381f2)) (q (w 0x43c0178018856f 0x1b8c3fc402f9516 0xbae22383dc85cf 0xa186c04b0fa5) (w 0x3dc441406b80d6 0x34c36043138012 0xcc625d80028633 0x620d1c1a30005)))) (q (q (q (w 0x2aac3f043338806 0xd560118388868f 0x1f8a1abcab70042 0x19ac337435d8012) (w 0xd7e0d881e9010a 0x1ba4378804b0dcd 0x1ca4024867886d3 0xdb6518878086d7)) (q (w 0x11b42078bed1239 0x116c112437b8706 0x115417a437d88b2 0xe062dd83c885eb) (w 0x38a11bc53f046d 0x10b410940e38a82 0x5e622d81788713 0xd21b6cb8f06d9))) (q (q (w 0x131c27a40358016 0xe3600488f68717 0xab21c8c27d0cb1 0x5b416f42ad8016) (w 0xe4e00485b085bf 0x8621cec4c509b1 0x63c17d41a98352 0x86612b8002831f)) (q (w 0x83c00142578abe 0xe9e25f8002841f 0xa1d6c4b10005 0x12dc00143af897a) (w 0x8361068002877f 0xa0ccc1990005 0x1e4001418d831a 0x1f603e800280f3))))))) (q (q (q (q (q (q (w 0xa03fc07f0005 0x1c4001407380e6 0x1a6034800280e3 0xa0a8c1510005) (w 0x5c400141918322 0x5ce0b9800282e3 0xa0bac1750005 0x554001414f829e)) (q (w 0x1de03b800282ab 0xa0c9c1930005 0x6540014197832e 0x9461288002832b) (w 0xa129c2530005 0x684001419d833a 0x5760be815c8007 0x2020d0c17d04b9))) (q (q (w 0x5f412c408182fa 0x5f60be825a84b3 0x157212dc153090d 0xf2629e825d8432) (w 0x23ea1e7c07f0635 0xb1c50443d783e2 0x114c07243d982aa 0x5be274816e81cb)) (q (w 0x13604f804d0135 0xfaa04dc4190449 0x3a421e85150e86 0x1b1442583e50b3e) (w 0x1ab442988bf0d72 0x1e6a1eec4e70a92 0x212c0be80e900d6 0x9ec61e43e58a8a)))) (q (q (q (w 0xfce03c810c87e3 0x621fcc88908d1 0x13f41b9808b147e 0x150c50884af08ee) (w 0x2b4c19a43fb85da 0xcc41e444018a8a 0x102e39d87f68793 0x14e456380430b6e)) (q (w 0x10363fa80090fde 0x2c3c21a8c7f10b9 0x28d220ac0d30b22 0x135c0dec64f037a) (w 0x9f42c285870aca 0x59c60f897c8837 0xe4429a861a883f 0x21ca1c8c41f04e6))) (q (q (w 0x1cec3f7442382ce 0x10d63fa842d8012 0x10aa15ec3ab0579 0x972215c167105a) (w 0x13ea12ec3310a72 0x5544a14437859a 0x2a7a21fc3ad08ee 0xfea027c2ef009e)) (q (w 0x11163f784038806 0x322a223c8a90e55 0x10f449a444d81d6 0xcc412b44518f32) (w 0x115e0a985da84af 0x54606a81510489 0x94411181530481 0x1b8c12e87f888bf))))) (q (q (q (q (w 0x115e198845688c3 0x5ee0d3817b0345 0x119653f853905cd 0x2bcc05d80b90bc5) (w 0x9f419d892106ca 0x16c3e982fb0742 0x22bc41789170daa 0x91c30e86230d8a)) (q (w 0x59c12a82170fe2 0x243f7846108ca 0x2c3c5ea87f686cb 0x11940b382550972) (w 0x1fe400487ef08c2 0xe4431e436586ca 0x1fbc12a80d90992 0xee423085390012))) (q (q (w 0x10d420a872a8723 0xe4623085450722 0x24a220ac42d05f5 0xd0c24987590a2a) (w 0x21d441785c90d12 0x91c0b3861d0c42 0x59c16b80050bd6 0x17ec07682fb0742)) (q (w 0xae403285fc81db 0xd0c4948758886b 0x17ac2ff8875105e 0xa0c002868d0d0a) (w 0x3b428c851d043e 0x82c21a82fb0742 0x2bca076c2d702ce 0x105407682df0a3a)))) (q (q (q (w 0x1e941c887d30742 0x1fbc23083650f86 0x1a3a076c2e70012 0x2241234283870e) (w 0x226122825102c2 0x58412886730619 0x55c0df822112fa 0x152c35c86c50112)) (q (w 0x3b43fa81df0ea2 0x55e068872a8113 0x55c04484b50e55 0x2dc2044c1df0ea2) (w 0x85c0bf80211306 0xb7e2ef86c50c6e 0x2242a5827d0d72 0xf5435887f70f4a))) (q (q (w 0x2242044c0ed0fea 0x62012c027004a 0x1ac0398197058a 0x65e4d681fe804f) (w 0x7fe13b827f0e45 0x268a173c0ed17d1 0x54c1288241042a 0xb9c0ab80ed0fea)) (q (w 0x18243ec862682af 0x2c342c98441043a 0xd1c36580f3187e 0x82c04487f10f4a) (w 0x20bc35c86c50c6e 0x152435a865d0d5e 0x1f0c1ea86b10fee 0x55c02587d300b6)))))) (q (q (q (q (q (w 0x126a044c0ed0fea 0x1ab445f86b90d8a 0x1d5c52d801881db 0x2d3202fc3b300be) (w 0x119c0068749069a 0x74316803513ee 0x3622a8541046e 0xdfc203836f00bd)) (q (w 0xb422a8345003a 0x2b8a016c00b001e 0x17e2a084550f76 0x17e41e683150135) (w 0x55e41c8b808137 0x121211bc2b3067d 0x620a7c4df029e 0xc3603582e780e6))) (q (q (w 0xc8a19fc0890fc1 0x71426843238c4a 0xe8c060830e838b 0x22941e383c5003e) (w 0x177c05980bb004a 0x192435788750d72 0x1812012c54d0d6e 0x171c2e585e70352)) (q (w 0x5b442583f101d6 0x294431b80b31216 0x1ae42ef80250d8a 0x2eb20d4c2170a9a) (w 0x212c1f8827d01d6 0x1f0c48581a902da 0x2cc3f887d30fde 0x177c3628637042e)))) (q (q (q (w 0x16aa187c54d0d72 0x3a43d743478dbe 0x54c06881050482 0x94437580790e56) (w 0xc3c2a686b90d8a 0x1de4404430f8e16 0x242c0b68122869b 0xcec05c827d0247)) (q (w 0x233464782f486cb 0x1d1a1bfc56d0b72 0x6a21c8c5b90c76 0x6a21e3c3911012) (w 0xc3c02583c70fca 0x2004089872c8353 0x6a618781a9078f 0x101e05b84cd020d))) (q (q (w 0x1b14185830d0676 0x10562a786b90bbe 0xcec091c0b90245 0x177c20a869b086b) (w 0x153c35c86370d8a 0x11860d4830f04fa 0x1b1418684070e81 0xdcc23644078d72)) (q (w 0x16e43a38345085e 0x18dc21a437388aa 0x9f435c85df0d8a 0x6a438684358a9e) (w 0x15fc45c41a988c2 0xaba0b7c2d502de 0x1f043e6800b0ce2 0xc2c20342af8096))))) (q (q (q (q (w 0x152402587c1080f 0x6a4157870504fa 0xe4415241a9861e 0xabc2cd87ac855f) (w 0x118612880fc855f 0x16e42b6857706d5 0x6a418782af07fe 0x2eec173810e855f)) (q (w 0x892173c25101a2 0x84e36c821306b2 0xc9405b86e100bd 0x84c207843b024a) (w 0x944071857902a6 0x49622a830b05ce 0x6407c806b0219 0x944092827302a2))) (q (q (w 0xc3c15781a90616 0x21c0478224824b 0x892047c04d013a 0x23c04ec395071e) (w 0x23c1978236811f 0x1b5c0fe821380d2 0x8de06485410542 0x3ea109c5410425)) (q (w 0x15cc1d882fd076a 0x3ee2a0832f0652 0x6405680b507dd 0x89417e849516b6) (w 0x8743008248816b 0x2d41ad86830ace 0x7f40f1821301f6 0x115461f82a10dae)))) (q (q (q (w 0x1c3c05988bf0a82 0x8da05ac40f0e1a 0x3ee2a786b90c6e 0x27ec191851505a9) (w 0x18dc05a82a1133a 0x1ab445f86b90d8a 0x50c386870f0166 0x1abc41781c710ea)) (q (w 0x2d637b80fb0a9e 0x2a0a07dcc150365 0x2dc064816f007e 0x1ab445f86af10ea) (w 0xb5201fc6b50cba 0x2f2c55886270a36 0x2edc52882b50c12 0x15fc01f8243042a))) (q (q (w 0x9fc13b86f701f6 0x54c0a180b504e6 0x1b14059870f0e1a 0x1abc41788750d72) (w 0x1ad432e86ad117e 0x6a418781250a9e 0x1184384403f855e 0x6a4025803f016b)) (q (w 0x3ee18283c4807f 0x115418582e70e49 0x12c0d487050f82 0x152201fc03f061e) (w 0x5be3838125880e 0x9f43ee83730e4d 0xb9c393416f82de 0xfc0b784550616))))))))) (q (q (q (q (q (q (q (q (w 0x5be01f8707061e 0x1b143568829192d 0x1efc0d4c5490d72 0xfc0b787d10faa) (w 0x5be00e8668807f 0xb6c077816d03d5 0x238c5ee85ae82db 0xaac14f8a1c8367)) (q (w 0x9cc1f5845b044a 0x33c55d85ad10fe 0x151405b80ff0186 0xcec3e487f70016) (w 0x1cac20080b7088e 0x1ae42ef803f00fe 0xb20f1c70b0a96 0x19dc379402d8b72))) (q (q (w 0x2aec19d86bb1096 0x7ae01684550016 0x2dc2a284cd0669 0x1ae42ef86c503d6) (w 0x7ae01f81e30a9e 0x3e007842f0ded 0x18dc38683650e29 0x1ae42ef800f0d8a)) (q (w 0xfc0f181eb0a9e 0x49413e87dc801f 0xfc0f18707005a 0x12c3f0400f801e) (w 0x78e19f870a824b 0x1d020f5c00f0249 0x177c36286370246 0x19e2091c5490d72)))) (q (q (q (w 0x9cc13e83ff0436 0xe944b641238246 0x7ac091869a8427 0x21343e84123801e) (w 0x86e1d783d883d7 0x48c11bc2710fa1 0x9442ec400f801e 0xa7e22c82248247)) (q (w 0x1c2c0078123007d 0x1c240258460855f 0xabc025800f05ab 0xc7420e82ba855f) (w 0x2c1cb807d1842 0x48c37b83af0dae 0x3c157803f08aa 0x31540fa851280fb))) (q (q (w 0x15b42bb4123982a 0x12c03e82d483eb 0xad40ee407d801e 0x7762a582970d5e) (w 0xa5e03f82510e79 0x1f4007803f0e0e 0x892007c07d0e4e 0xbe412f403f991e)) (q (w 0x15602a84a3094e 0x414287819311b1 0x1c841cc84470406 0x3ac03c84e505f2) (w 0x1bac25184a701d2 0x242c0af884b0042 0x1b1410b848d00aa 0x11dc50384770fe2))))) (q (q (q (q (w 0x1974385872b0a7e 0xeb42a586b90d6a 0x1560f180b3001e 0x1f62d682cb090d) (w 0x1f2006c5b90019 0x1f601a8155099a 0x704082c0211759 0x75c24587ab0066)) (q (w 0x2dc05c81450067 0x1c5419d813904fa 0x85c37b837f044e 0x154025853f0016) (w 0x1b1400783ad0166 0x1b1403e86b90bbe 0x15422a854f0d72 0x3c23b83ad140e))) (q (q (w 0x2e4207803280fb 0xcec0a28a6703ba 0xdfc1ff813904fa 0x3c29f800b075a) (w 0x1b1410b804b0166 0x152c35c85df0cf2 0xcca019c07d00aa 0xbb41df83cf058e)) (q (w 0xd8202ac87902ea 0xec4484801902aa 0x24140a78225037e 0x5cc0ba8477077e) (w 0x154385407d90f2 0x5e44568224829f 0xbb41df807f14b2 0x3c0a7803282ab)))) (q (q (q (w 0x2fc158414f83c6 0x7cc4e3818b0766 0x81205fcb8705da 0x8120c5c327120a) (w 0x2c405682c1149e 0x75c08380190916 0x2dc0a2822707b2 0x1fc19d822b0cf2)) (q (w 0x62c1ff827d042e 0x53c05f847715b6 0x2c0078033077e 0x2c5fd8678815b) (w 0x2c1df80bf00fe 0x20b4266800f05e2 0x129c17880ad0c1e 0xefc0a784770a7e))) (q (q (w 0x2b2058c033001e 0x2c40af817510e6 0xefc05f8709001e 0x12c005800f0066) (w 0xefc05f4033829e 0xe42c58244815b 0x2c623b8153090a 0x14fc23b8adb00f9)) (q (w 0x91203ec00b077e 0x121c01c835114e2 0x11dc1d68153090a 0x18fa0a7c251017f) (w 0x281c01c8907053e 0x11dc1d681530162 0x62e110823c8163 0x9440aa80b10549)))))) (q (q (q (q (q (w 0x2ca2058c033001e 0xb3c22c8b271586 0x121c5038907044a 0xeb429f847702a6) (w 0x1a8400780330162 0x1a84007807d0066 0xa7419e407d8066 0x8940d681b108b2)) (q (w 0x96c503835109c6 0x11dc1d68153090a 0x15e42e28033001e 0x1f60f1854500fa) (w 0x2c622a85b902dd 0x14fc2dc8c5902dd 0x57c5c5415588aa 0xc41218003042a))) (q (q (w 0x138c0e981db059e 0x1214243803906a2 0x3c23b83ad02a6 0x3c00580ad02aa) (w 0x1f603e803302df 0x1f402580330169 0x7aa03ec7d30067 0x1ae4362800f001a)) (q (w 0x1c1c019807d0a96 0x105403e41938066 0xcc0c987dd046e 0x1ec20c9c0330e0e) (w 0x6b6287850d03fa 0x5be03e819302dd 0x15142dc81f50ce9 0x1f60b7807d0326)))) (q (q (q (w 0x1f40c9814f001d 0x19d203ec0330e0e 0x1f43838545052e 0xce019816f0326) (w 0x1ae4362883b0fdd 0x10aa03ec0330a96 0x193407483eb05a2 0x1ab403e8455029f)) (q (w 0xcc2a686b90d8a 0x44c32a880082df 0x153c35c86370e5a 0x1f603e803302de) (w 0x143c57384d50e5d 0x16e410589b509ca 0x1f4118869a82df 0x4fc35e407d8066))) (q (q (w 0x9d4075811e8327 0x2b9c0b0884b07e2 0x9410587e71216 0x18dc03e8a390f86) (w 0x19743f385ff0d8a 0xcc2a786b90d6a 0x153c35c86c5099a 0x153c35c86370caa)) (q (w 0x2c4c2cb41db8066 0x1cac2b682ab09ba 0x89435c86370fee 0xcc2a7845908b6) (w 0x1ae431b81db0caa 0x620edc0330a9e 0x8941da874f05f2 0x24ba0eec2250ae6))))) (q (q (q (q (w 0x4d41de86050c96 0x172a09acabb0326 0x15f430286290426 0x79209ac13504f2) (w 0x1ad40b081e70402 0x85c2a786b90d8a 0x172c27986048327 0x64c09a80b3002a)) (q (w 0x2cc36286ad0496 0x23b437786af10ea 0x85c2a786b90bbe 0x212c226817e802b) (w 0x1b14125890b02c2 0x202456f8135842e 0x520c9c01b0166 0x1524357882f069a))) (q (q (w 0xd424680330326 0x76c22a807d001a 0x2c62c80b08327 0x1c540ed807d0a7e) (w 0x1c3c00a40b18326 0xcc03e848d0162 0x12c3f080158326 0x64e26e8b468163)) (q (w 0x18dc32e816f05ea 0x12c2a786b90d6a 0x14fc62c8033003a 0x1ae431b8aa4803b) (w 0x741ff820b0a9e 0x5401980b100fa 0x27a427581aa802b 0xd0c0b380ed0392)))) (q (q (q (w 0x1b1431b8ae70fde 0x1f9c2a786b90bfe 0xcc2a786b50cba 0x1a4c0ee401d802a) (w 0x1f61a082ab01b6 0x6fc0c181450509 0x32344dc815f03e2 0x1f427b82f30726)) (q (w 0xd041be80d10a82 0x1bac57382730e56 0x18dc10585ff0016 0x54019854f0d72) (w 0x1c2c00a82a5003a 0x7c1ce8122803b 0x3b41a18be309d6 0x20bc43a85ff0416))) (q (q (w 0x30fc35a865d0d5e 0x1f62a786b90c6e 0x21d45e58a811829 0xad455840b1905e) (w 0x2b9c13b807c81b7 0x1f62a386b90c6e 0x5be3f787f10f4a 0x76e00e8033002a)) (q (w 0x8841c685a70b55 0x3ac0ff41e58a5e 0x21e43e180650276 0x1e940c1818902be) (w 0x5140f5c20b0fe2 0x2b9c06882730486 0x15040f2872b187e 0x17fc36286370af2))))))) (q (q (q (q (q (q (w 0x171401985470d72 0x742bc80150a8a 0x24ea0edc70b03b6 0x51412182210446) (w 0x21c139812703d6 0x1cac61f8ae701a2 0x18dc36285ff0dd6 0x5bc1be854f0d72)) (q (w 0x5400e81db0e16 0x244608401d8066 0x15cc33382248123 0x5e411241278a5a) (w 0x5541c8416f970e 0x1bb4074876283b7 0x1f9c61f807d0276 0x1ae436286370166))) (q (q (w 0x6c2a486b50cba 0x11540688bbb0032 0xbcc3c141e58616 0x9cc0748af507d6) (w 0x6c61f8ae70276 0x18dc0f2820b1142 0x1ad432e86b90d8a 0x76c35080330a92)) (q (w 0x3445dd80190016 0x741858455002a 0x1f9c61f813a83cb 0x1f9c03e872c83d7) (w 0x7c62a486b50cba 0x7ac36c80e91681 0x197435c86c50c6e 0x35400d85490d6a)))) (q (q (q (w 0x115405981f1006a 0x2c0ed86a103ca 0x76e00e80150066 0x67a0eac1e903a9) (w 0x55a0cfc4550b5a 0x55e22a84f705e6 0xe2073c0e702dd 0x1f4386416f8a76)) (q (w 0x197405987e70d42 0xcc00a85490d6a 0x7960ed801d06e6 0x7960f281db0ded) (w 0x2dc24b80fb0311 0x8f411f84e5028a 0x14b429a839f13fa 0x1abc43a86b90bfe))) (q (q (w 0x3ee10586b50cba 0x12aa064c0c90d3d 0x8f42d481450c32 0x17fc2a0853501f6) (w 0x15041f4820b0d72 0x77207dc2f908aa 0x11540ab82270612 0x147c3f98bf082af)) (q (w 0x55c074824903d6 0x9cc064800701f6 0x17fc362863715ce 0x197435788750d72) (w 0x82c00e85490d6a 0x540f284770066 0x166c38287ad0dae 0xcc0ed81a1002a))))) (q (q (q (q (w 0x7422a80e70a8a 0x760ed86f703ca 0x492073c5b903e9 0x1fcc26740fb803a) (w 0x87c1d286a4824b 0x61c295818282af 0x48c32781610bd2 0x24f20d0cc1518aa)) (q (w 0x3bc075893303fe 0x76e10581250476 0x197435c85ff0341 0x20bc43a81430d6a) (w 0x76a0d0c5490d5e 0x9fc13b81a10afe 0x12c3f287a10d2a 0x1ae42ff86c50416))) (q (q (w 0x1524357882f10ea 0x76e34a80328343 0x8d416088e512a5 0x18e420484850906) (w 0x2b6c113812f0256 0x39c07e8477095e 0x76c139853f01a2 0x1f43f181a10f82)) (q (w 0x1e8400a80e707fe 0x12c07d87090fca 0x743948033003a 0x763e980158096) (w 0x11dc0f784f911f5 0xb045088879095e 0x6c09a407d8a82 0x1f5c0a787d5006a)))) (q (q (q (w 0x1ab400e84550f3a 0x542a486b90d8a 0x3ee00a87070066 0x13943ea80ed0a91) (w 0x2c3ee834502aa 0x3b600e8033002a 0x6c3b180e903d5 0x1c9c4468bbb0032)) (q (w 0x7422a830b0dce 0x1ae4362863701f6 0x3b42a486b50cba 0x543838033002a) (w 0x2134073872681db 0x1ae436280ed0fa2 0x1f7400a801d0a9e 0x288c287401d802a))) (q (q (w 0x59c1b184410716 0x154c5b7821d02c2 0x3cc365897d187e 0x1ae436286370d5a) (w 0x82c2a486b50cba 0x743ce859b01cf 0xcc00a80ed0fa2 0x7613e817e802b)) (q (w 0x3642c680530051 0x9cc42a40298ba6 0xf2c05b83511576 0xfb2019c431062a) (w 0x1504019837d099a 0xce2b680150756 0x177c01982510051 0x17142a786b90d8a)))))) (q (q (q (q (q (w 0x14e00a85410a8a 0xcec09c83551095 0xee43f787f702da 0x1b142ef8033002a) (w 0x4e2076c54b0d72 0x3b43e6833b06ae 0x177c01980150772 0xce2a586b90d8a)) (q (w 0x2c541bc8a15068d 0x117c1be822507c2 0x174c06c8251069e 0x38c029803309f6) (w 0x16c00a83ab0a82 0x1c400c4033802a 0xcc385405380d2 0x1c626681b48067))) (q (q (w 0x153c35c86c5002a 0x5dc13981f881db 0x25ac0a982cd0032 0x1eec34e83cd081e) (w 0xc2c38240fb8756 0xb3407d8019060e 0x1ab445f896b056a 0x1abc41786b70c92)) (q (w 0xeac3dd869d0a8e 0x540fd872d002a 0x10dc00c40fb8d42 0x26d407680fa81fb) (w 0x17c1f0837905a2 0x541d585410066 0x1ae4362807080bf 0x5c01940718a9e)))) (q (q (q (w 0xd2019c05f002a 0x1c2c00a8033087e 0x1ae4362884a80bf 0x54038805e81db) (w 0x256107809480e3 0x1eec1f086670135 0x17c00583ab0a82 0xce00a803300e2)) (q (w 0x150400a83ab15a9 0x1c6059813480bf 0xfb458a80f701f9 0x26e00a83ab0a82) (w 0x9a4112845d0fdd 0x1cac168842101d2 0x174c06c83ed062a 0xcc1d5854107c2))) (q (q (w 0x3ee385801500be 0x1ab404d842b0e19 0x89416886670a92 0x17e41e68419062a) (w 0xeac2a083e10f76 0x5401980fb00be 0x35c00c40338016 0xeac06c831480bf)) (q (w 0x1cac21984108137 0x116c22c80150e16 0x19ea019c03308aa 0x167a06bc0c3019e) (w 0x168a07dc4cb098e 0x1bbc09a40fd83ce 0x153c03886b88273 0x15b4647837c80e3))))) (q (q (q (q (w 0x53e00581810b6e 0x21740c084dd06f9 0x6061d6848482ab 0x1fba0d0c29102b9) (w 0x96444d41138226 0x6d42de870a836b 0x12cc2d287de83b7 0x44c0ed8a750fa6)) (q (w 0x255c38541db8012 0x255a0eec53d0662 0x2e3c3e941e58662 0x76c0ee821914ea) (w 0x114c1e841db881e 0x2a9c053870b03cf 0x4da053c7070016 0x237c3ef81378b76))) (q (q (w 0x29c53a829b0fa6 0x29e20781db0b22 0x1a8a0a7c14f0ff1 0x53a0edc82d099a) (w 0xf2400481130966 0x2e3a0a7c40f0e16 0x6844ee41e984b2 0x137464783491606)) (q (w 0x11c41b882250ece 0x6862de81d903d2 0x103c0a789570662 0x10b41e4414f8a7a) (w 0x7a60a785910e16 0x1c5a0f5c27d15f1 0xef436d41ef826e 0x2f540bf861102ca)))) (q (q (q (w 0x158c0f5820b042e 0x200a0f8c0b304fa 0x103c0f881370e76 0x53c2c880a70012) (w 0x237c38640a783d2 0x6ca0f7c1ef0012 0x33c00c41b380fe 0xc34086810f01f2)) (q (w 0x7bc10c81b30626 0x53c2c881e9014e 0x53e37b80a7881e 0x16f41b881d907bd) (w 0x79e0f38aa683b3 0x1fbc0f4c4b30ff1 0x24259872c83df 0x103c39581370e6a))) (q (q (w 0x29e053814f0792 0x20c00c414f8e26 0x14c0f8c375011e 0x27c043822483e7) (w 0x7ce0298c3703e6 0x10f42e880b70451 0x3943b382dd1026 0x82c0a787f508aa)) (q (w 0x304402641f5814e 0x24ec5b481b1036e 0x9cc096812f0152 0x30dc207814f03ea) (w 0x1fd40728087089e 0x23e40d6404d814e 0x139c1db81db0d32 0x85c25282750ffe)))))))) (q (q (q (q (q (q (w 0x63402b85d116f6 0x7b405b81fd0332 0x434083809f012e 0x6ec2bc804d00f2) (w 0x8bc61b80870b7e 0xce42278453087a 0x1d9c16e84551026 0x53c3fa840f01ca)) (q (w 0x14b45b1404d814e 0x29c02686f0812f 0x1ffc53d8034809b 0x134378817d0966) (w 0x29e2054c0a7029e 0xacc01a8b6902fa 0x11a46108c3701c6 0x204c378812d8a82))) (q (q (w 0x1fd40a7804d0152 0x2622054c40f014e 0x139c0ed81210252 0x1ffc1f5822900ae) (w 0x15e01a82dd0032 0x22bc132826d1205 0x28d40ef861d0412 0x3a4139890d1096)) (q (w 0x15c00d87631232 0x15bc46083b50222 0x20141ac8c37072a 0x166c2df84690706) (w 0x1bc402bc00b08d6 0x1fd4054840f009a 0x252088c0a7029e 0x20c2d9828b0126)))) (q (q (q (w 0xacc08a80351232 0x30dc1d88a4f01c6 0x15042348c2106b2 0x20e185830d0b4a) (w 0x2a408888130de2 0x1fd4207814f009a 0x1360538731014e 0x98a049c00b02a9)) (q (w 0x1dc10d409589de 0x29e00581be80ef 0xcb2054c00b0a01 0x2c51241118016) (w 0x4860058970822b 0x17c2094c00b0c89 0x2c055414f8016 0x55600583168157))) (q (q (w 0x21fa0c6c00b0631 0x2c05641b18016 0x2e005819e815b 0x1b0a0cfc4030e25) (w 0x67c0bc8a5900fa 0x424061830c833f 0x3ac2e541b7821a 0x135408a41bb81de)) (q (w 0x27c0d6820f041a 0x8bc0728463010e 0x10bc378807900ae 0x237c0ed88110d32) (w 0x1cc438987f509ce 0xe2437840578ffe 0x1c4c5b4811b0026 0x301c0f840138e62))))) (q (q (q (q (w 0x20b436186f10c5e 0x3a416e82490ece 0xc344088013020e 0x38c185845506e6) (w 0x1fd410b80571026 0x204a009c7310e26 0x4c02bc7ff0966 0x45639d881080f3)) (q (w 0x1fd43ff807906e6 0x1bc2009c0130e62 0x27144568199011e 0x30c5b481b10e02) (w 0x6cc03f81a5066a 0x1c4c39887f50026 0x39461086f080f3 0x10bc03c82dd0ece))) (q (q (w 0x1fd400986ff0b7e 0x1da03cc7130e62 0xb400582dd01fe 0x1fd400981b300f2) (w 0x15c005c7130e62 0x15c016811480af 0x1c4c3fa80130ffe 0x1143ed400b8016)) (q (w 0x4e38987f50e62 0x150c179845307f1 0x6dc0ca8936808b 0xbe43b3890705ba) (w 0x1d402283db0d86 0x10bc2a18477075a 0x2c389800d0e62 0x31ac0778248801b)))) (q (q (q (w 0x85c49086c70d8a 0x20c5f9404584fa 0xd45b3876700af 0x1144098455140e) (w 0x1ecc0268477075a 0x1fd438987310016 0xac08740458172 0xecc01a8b69107a)) (q (w 0xae33384530236 0x18443b28273012d 0xb7408480b716d2 0xac361876709ba) (w 0x82c2a1817d00ea 0x11dc3898731085e 0x21ac32a402b8016 0x1fd203ac27d1242))) (q (q (w 0x221c234400d801a 0x4c02282f680ef 0x12aa006c00d1022 0xbcc29884a10322) (w 0x4e2a1866709ee 0x43c0098b6700ad 0xc3401a8767019e 0x34409830b08aa)) (q (w 0x1fd438987310016 0x4e3fa802b001b 0xbcc2da83d712c9 0xae22a854309ee) (w 0x2d9c361812d00ed 0x1c3b381270056 0x1d44098455006a 0x13400680131022)))))) (q (q (q (q (q (w 0x1c4c39887f50016 0x3402a8712801b 0xbb40cf40138016 0x2e009800b001a) (w 0xaf2006c3310aad 0xd6c54b40138b6e 0x15629e81e4808b 0x2c4202bc1dd0015)) (q (w 0x237c38b40778662 0x15c2c880090e1a 0x16ec00640578016 0x2c02b853d0e16) (w 0x79c212822480af 0x2401d407988a6 0xee38b800b00ae 0xec38585bb0369))) (q (q (w 0x2a01dc00b00ae 0x2bf202bc03b0792 0x7ba041c11101f2 0x109c0ec408f8012) (w 0x200c03a83c6812f 0x1cec08140e58012 0x1cd421781a081df 0x12cc07780570016)) (q (w 0x134005805701ca 0x23e0058057011e 0x2421c82670ebd 0x253c37540ef8b6e) (w 0x46c5a1801916ee 0x323c155837d06de 0x16dc049801301de 0x38c189853d0ada)))) (q (q (q (w 0x102c3f740138012 0x1012009c0090026 0x20bc2c285610c76 0x40c13e86550c62) (w 0x4c22a85bb0722 0xec026808f0012 0x1fba009c0570016 0x15e1e4800901ca)) (q (w 0x1cec2c8805d03d1 0x103202bc3c900ae 0xec1e480570df6 0x2e026800b0026) (w 0x204c00586e30fd1 0xee23b81808027 0x1360fe81f30de1 0x17a02bc8590fb5))) (q (q (w 0x1bc411405f818e 0x11c41a48c5e80df 0x144026408f88d6 0x16e44088aa5066e) (w 0x2134416862f011e 0x10a40d780d30026 0x1fd4398800b0fd2 0x9f40c740138e26)) (q (w 0x23e3ed82fb009b 0x1fa440287cb0026 0x1b43ed40138016 0x1612036c7f50e26) (w 0x103c1138bcf008a 0x27c0438c5f1842 0xe5c0fe82031026 0x1b543788aa51316))))) (q (w 0x20b4362882f0c5e 0xbec13e884d0c3a 0x1cc4009807f00da 0x1c4c00587e90f66) (w 0x138fea 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8560081975006121230376),(2,1823994134176776196),(4,2040039),(5,14429388853),(6,140754200477736),(7,1148544363044741160),(8,1121520016971981000),(9,136347495342120),(10,17114497145),(11,123709488275657),(12,9798992004),(14,238052656455721),(16,20804182023),(18,37481164997547636772216837),(19,8597011484801921089576),(20,636377653827542561888771711028),(21,631424986422679044703336316969),(22,9408979012007084236953),(23,828753051414331538),(25,17114521721),(26,1040453574142926980),(27,93697396390380551555817481),(28,8560307180278673342613),(29,129757875568680),(31,9445872513898600054941),(32,9408961009154117541940),(33,1121514518205374516),(35,113945944467116214760931332),(36,139102516093015),(37,8120885333),(38,4612163447822349836341),(39,9076766475296462413959),(40,120410818715796),(41,80274080735272),(42,1139547610023649320),(43,1117009264344236119),(45,14295834777),(46,1139547610023649481),(47,117108257235078),(52,79723788034088),(53,84121834545192),(55,9150274191577006022776),(56,544993832585207812),(57,84121834528808),(58,572025878327238697),(59,140204444491816),(60,1013432526336352469),(62,9408879927317052858409),(63,110511187370024),(64,7379346223155702169641),(65,74356870952121120821756036),(68,15033638999),(69,74357498236005668173193351),(70,15053115179580162408514),(71,74961222776084496921468981),(72,7637749278217530892329),(74,2576175538225186111841110736715820),(75,1139547610023649493),(76,9187325323304106098740),(77,968391031631585332),(78,123709689569425),(81,170427859247123),(82,981897982155620454),(83,12483674284),(84,139100905914420),(85,1040451924875976851),(86,9408879932815282085928),(87,6896281734222448145957669121867780),(88,15385602461157894611029),(89,67),(90,117653515960360),(94,234198726703366148),(95,76170849986356776333115432),(96,37480611536681379645956162),(98,84122639949876),(100,846777895552598068),(101,117108525670534),(102,968391031362994228),(104,86321931657268),(106,84122639835188),(107,9371653138708589232254),(108,117108257234996),(109,887275653220180050),(110,117661972291668),(111,117108525670452),(112,117107988668468),(113,1148544363515273416),(115,4649142523054520811561),(118,25300475926),(120,139104127500494),(125,25636626539),(126,14093884495993535635503),(128,9187446908949172985908),(129,138555177050236),(130,6288309568145707497321483282481170),(137,139103657238630),(139,520010942184143745670088409442779130085420),(140,1013428127148482695),(142,69827377963111),(143,49183585960216651305650352748297863172),(144,77077544414117043620905126),(145,4237642539859651407796473772545810763698520108),(146,841888690619293825156612694021),(147,9408970008107035582668),(148,1153060607928680605),(152,20804157467),(154,15975357785680413794308),(155,1148554809278431447),(156,130870684562777740048506921),(157,11437458731452430729220),(158,1612345296749641766),(159,14647097636781151133702),(160,227057674805286),(161,14021056788617746817097),(163,16979255381),(165,9408956492909435781240),(166,1315079681447600132),(167,1153060607593136285),(168,6936804518167793008680),(169,11073388584),(170,8560248631284561641524),(171,1860053722890674195),(172,69827109380137),(173,11074052148),(174,774709854475821097),(177,1612345298024521769),(180,1148554809278275741),(181,128462463042712374295805999),(182,207264854646791),(183,574468258676400430279296196660),(184,96218475716648),(185,127005338427432),(186,127004801294376),(187,959370085729984564),(188,1148544913002586313),(189,70126183868674899044253736),(190,136351857418281),(191,238048294379561),(197,846779546632224820),(198,1013427026496037017),(199,3911101603528149794869),(201,1148557008301686989),(203,14906365385719207501862),(205,13208364209366475989071),(206,6789194543930004275240),(209,8560118003803140194344),(211,8560118009300698333224),(212,66527366406217),(213,37480611392548597437677612),(215,1013427027301343385),(219,828748653367836712),(220,1139532216122646649),(221,218257487486980),(222,17614096576439607659654621670848987140),(225,1387141674136117293),(226,202315508719661),(227,1711436583985127484),(229,572025880273395757),(230,202331615248429),(231,1144053407936053374),(234,801735851965055028),(235,9298226487218117181493),(240,1117010363855863893),(241,1835222),(243,1013432526470570197),(245,572025879065436201),(246,7674773355910401163398),(248,557138911773334887366260826248),(251,139102583947408),(253,1013428127953821748),(259,1657393387718156329),(262,97318524297256),(264,8744716073670656098356),(268,136901614051368),(272,12550823988),(273,12013690932),(274,14631420108),(275,123709890871453),(276,9150274193776230670389),(279,9445746396616157536401),(280,66527366127657),(281,103916265431092),(284,103916265185332),(288,828760198978109492),(289,846774597487591476),(290,846777896022474804),(295,9187491968584946090036),(296,101715093651496),(297,136901613223976),(298,136901614051380),(299,140754199715880),(300,101715026550825),(301,1044959371517657128),(302,140204443901992),(304,170428396429334),(306,1878070867628875802),(309,117658012811350),(311,14362280022),(312,8120885301),(320,9335065897534787518516),(321,307042076292137574543382822956),(322,842263300809064500),(323,1148541614467727558),(324,16711860310),(326,9445872477611964604468),(327,139100905775156),(329,118211795386501),(330,990909030103982132),(331,905309847032332328),(333,116556286443604),(337,9076811512392852275335),(338,138548733771828),(339,262474421489161483201370275844),(340,32039670540121858879045636),(342,8560307180824805031988),(347,136905707946024),(351,123709756711113),(354,828752501658509364),(356,117111746961556),(359,954875284611965060),(364,139103053717710),(366,9150553418602596302968),(367,1950106471836909621),(368,14095024016102882517052),(369,345767763258634889695437556463690940997638),(370,6653437517734143558468562321473542),(372,123709689569481),(373,1540278906820091926),(378,1148541615004549206),(379,69827377405972),(381,8322211925),(383,169328750534676),(389,1148541614467260563),(392,1153061707440685201),(393,1121514518138265747),(403,140204712927451),(405,120960574529669),(408,16712015912),(410,9150490368207746138165),(413,169333179719700),(415,15034138777),(417,162734633459748),(421,170161290184051369954878238237849739968556),(426,378322711207911430),(428,1013430876867518609),(430,136903559790678),(431,6383280597668063223860),(435,93089723346285693870686214),(436,136353804877968),(438,1139547610023395484),(440,140752589652175),(443,572025880273846364),(445,940911809411379047304468045905),(446,140202699579596),(448,140204444491995),(467,136904835670056),(468,572025880273846332),(470,15638257704),(471,15638011944),(477,1040449725516685447),(481,32038969419713175794016260),(484,136903627317288),(494,968343746994036789),(498,767587206482832705976741601333),(499,1135034664614502596),(504,21475270701),(505,828746454143213608),(509,1144041313375166610),(511,138552828133500),(513,1144041313375166617),(523,9334881253798960111668),(525,63140865363455057254170369403197456388),(527,56630687793193),(529,169881459138601),(533,227056063922217),(538,4612231010612853252136),(539,968391028141760564),(546,9371954913971973333094),(552,13909813375322787487782),(555,1121513415471693864),(559,689132116713570344),(572,13577362136837067915312),(573,1139547610023633084),(575,76774648804344395706376245),(584,69827176489001),(586,1013422626637512837),(587,202317522141225),(588,69825901346857),(591,207266465562646),(601,69825901010985),(609,66527634972710),(612,1121531562715979828),(614,20804984885),(617,959382182505422900),(624,9445854489604620198089),(625,138554371571884),(637,968391031027605556),(639,1697926886896295984),(641,1013427028241186973),(643,207266465685557),(644,990887036851560596),(656,1945622115810689074),(680,544961945942654984),(681,227054990180374),(684,1148554809748234424),(685,1153058410314539060),(693,7416298266895443984530),(696,1022418281489924148),(705,1153058408234164276),(708,9335065929424986906676),(712,16913473660),(713,202316515500080),(718,1697926886695206991),(740,3481897),(743,1751958533056086060),(745,990910129816936500),(747,8560226109434912448583),(751,3547445),(754,828746453807570996),(767,3547433),(768,15237560077027937501207),(769,14352044320389790793794),(770,1783483730447679532),(777,1108003719121936531),(779,20804984870),(783,9335160510514854535318),(788,26643054691),(789,1112492474402897972),(793,74659729605326637284753460),(795,3547457),(796,16913375373),(797,1153061707440644303),(801,3252551),(803,1139494275454263349),(804,3514697),(805,27381252195),(807,14610298737421724516418),(814,3481969),(816,117661972496505),(818,1144031967324389497),(824,139103053611080),(826,136353804877980),(828,117661972529273),(831,1842040974185308206),(837,27649343536),(845,1035945576267456614),(846,117107988676660),(848,16912449588),(849,1860104853671370855),(851,123709353992340),(852,113811198795911),(853,3800421132488621236246),(856,139103255052409),(857,1139534415078768788),(866,3547447),(868,3137857),(869,20804460594),(873,1013430326977044532),(880,950360687451996212),(881,1040471),(897,1148541615004549255),(904,1144041313375207625),(908,1139534415213011092),(909,1112490274037334068),(911,2576175538225186111805923142975492),(923,67627347927078),(925,68726389383209),(926,828748653367722036),(928,66524480446484),(933,1153060607123661005),(945,707149264204210309),(947,1013422626637553797),(956,208915598762037),(960,139102583947420),(968,47834460635186),(972,1697979119738609705),(979,841831266642862133021270769670),(981,116561655931021),(987,1013431976244936861),(995,9372081032905092726991),(1004,14021182889409796218953),(1022,227056332455986),(1029,140204444491977),(1036,210015244755038),(1037,1540282755446382614),(1044,3383639),(1046,3383607),(1047,3416445),(1049,1071984270166614182),(1050,210015244730471),(1057,188574767759382),(1059,138003474981012),(1061,20804182038),(1062,20804460597),(1063,9298176938828740665508),(1064,1148539965200285846),(1065,3383679),(1068,8523538517),(1072,1153060609405583580),(1073,139102583947416),(1075,1013393487498772552),(1082,3416405),(1093,833251703239147560),(1096,169328347742228),(1098,1139547059529613432),(1100,262470492037476332793191841836),(1102,2535563671855448907461402873413676),(1109,139102516387987),(1119,3383655),(1121,1531270607113969684),(1122,140204444491960),(1131,905307647808536721),(1133,1139547610023633044),(1135,69827377815605),(1141,680113371110629461),(1153,169328817643556),(1155,1139538264241840292),(1157,20804182054),(1159,9076811512392852299977),(1164,8117414155484079988869),(1171,9335034403677772824780),(1172,208915598884909),(1177,234199826416320516),(1191,7674552683927042113669),(1214,20804460582),(1230,563017031751532604),(1236,69827377963102),(1252,3800421137436624887830),(1253,9150490368207477612664),(1261,210015244755054),(1263,544961945942671368),(1266,202317387923497),(1268,170428396429350),(1270,20804755494),(1272,1531345375045763092),(1274,1153045214095073425),(1285,13208332681420103868489),(1287,210015244501051),(1288,130857387614409),(1289,2576175536713622981926657091674158),(1293,210015244632123),(1297,37782953658532082238308398),(1301,10920747237604623458342),(1304,1139547610023633080),(1306,32988905996310),(1316,8117490733720443977873),(1320,170431214927919),(1324,140202431144134),(1337,1139534415078654100),(1343,136905708085432),(1347,210015244574814),(1349,101165338624135),(1350,135805256892580),(1366,69827377963118),(1373,169328817643540),(1379,140754200477897),(1381,6896326306411165735022234807320596),(1389,9408884439714182586569),(1395,21475328041),(1396,9335178530960543547549),(1403,139103322218580),(1414,8255381526),(1418,1108007568553951367),(1420,1121518367436087431),(1423,13577943186409672802365),(1427,1108007568822427783),(1444,1148557009039925461),(1455,138554371514557),(1457,9335178530961348853917),(1459,9150598491985956544632),(1470,14094443003379419758719),(1479,1139547610023649464),(1487,572024229797994543),(1488,119861063303365),(1501,999917325045104775),(1502,117112150016197),(1504,170427859460137),(1506,210015244730415),(1512,169334790332452),(1521,1333122117772058632),(1527,8523817047),(1552,1013431976714641553),(1556,14647012054643396198404),(1563,9150598490336890331256),(1567,21475860525),(1570,262474118076930293647676858374),(1576,76170886942895869164757156),(1580,1148557008704381135),(1583,9408956494009484279928),(1587,6789090944640732332085),(1607,1153060609606656157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596370 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1fd4389818d0e61 0x2014047801302fa 0x11600587cb0fd2 0x1b615086c913b5) (w 0x204444a817d0319 0x4c3fa87130016 0x1fa40be8c66810f 0x21c13e80130016)) (q (w 0x1c4c378807b0e62 0x2c0f14013808a 0x21e1d384e0808b 0x16441b6888b0ded) (w 0x1cd43a58702811f 0x17c259847108d6 0x236c2de80090e5a 0xdb457b808f04b2))) (q (q (w 0x1ca42c882fb0f02 0x17e02280130016 0x1cb446f80770e69 0x11402f80130012) (w 0x2439d872c80ef 0x17e009805f00ee 0xcc40a7820d0005 0x140c1cd848100a6)) (q (w 0x21841b88471191e 0x340b885230a4e 0x16f421780870252 0x3646d80cb1156) (w 0x236c00680d304b1 0x95a006c1031462 0x15b401f40538b7a 0x14c25981cf0702)))) (q (q (q (w 0x16f4006886306e2 0x114081842f0226 0x17c00980090016 0x1c1412e87ce801b) (w 0x14e10c818c807f 0x1c5c2dd83110dad 0x24386842911be 0x17c009805300ef)) (q (w 0x572029c045001a 0xdc42aa84850a12 0x14c4028832b1742 0x6340eb8429079a) (w 0x15e403b80d3035e 0x4c00680530852 0x9ba028c05f008a 0x9743ef40538016))) (q (q (w 0x243ea870711be 0x1de00680510026 0x6dc475825d1005 0x237c004870d0432) (w 0x17c006805300ee 0x1afc3bc40878026 0xe8410b804d0ffa 0xfc006805300ee)) (q (w 0x1f5201fc013010e 0x1f7a026c00911be 0x2dc17b40779016 0x1c3410c807f021e) (w 0x319a043c8df0012 0x21c433821900fe 0x4c029803f0602 0xfe006827d008a))))) (q (q (q (q (w 0x1fec3ea818f0f89 0x9f402880130012 0x14e005826f001a 0x9bc029827d083d) (w 0x14e006803f0016 0x2ec03680f50e3d 0x1d417b8a350172 0x82c13e80090ff6)) (q (w 0x6f2026c04d03d6 0x106a036c2a7027a 0x71c03683210826 0x2e40bf868d0d8e) (w 0x108c115833b0292 0x200c406821702ce 0x9bc026807702d2 0xfc10580530166))) (q (q (w 0x4c004800b04fa 0x114028800d00be 0x1ccc02487288017 0x4e138800a801b) (w 0x132c263859f1019 0x214c09980fc807f 0x11600585470d5a 0x311413a813104c9)) (q (w 0x9241f88021008a 0x18dc3578217048e 0x2c2a386b90d8a 0xcc38b870f008b) (w 0xb7a026c00b0e12 0x191c38a827d0166 0x2c2a386b9009a 0xcc1ee8716809b)))) (q (q (q (w 0x4c026800b0e12 0x1c54074861e809b 0x150c10b85070492 0x152435c86c50e1a) (w 0x14600580330e2e 0x2cc02881390e0d 0x2c2a686b90e1e 0x146384804d0e16)) (q (w 0x1b8c029c0b301cd 0x1443238715009a 0x8c402640518016 0x1f8a026c0510016) (w 0x892028c8030066 0xcc3f5405f889e 0xcc3fc406d902a 0xcc40640758fc2))) (q (q (w 0xa8c00c40778fca 0x212c09985a080ff 0x1ab442986b90d8a 0xa82043c00b0a92) (w 0x21a047c27b0386 0x44c39640878ac6 0x14540cd40939002 0x3ec2cf81170b46)) (q (w 0x1fe400b87de813f 0x1f3a00bc0330f9e 0x1ca205cc7c10066 0x1f7a05dc7350066) (w 0xecc48740c7802a 0x32e2a1871107f6 0xb8c25184e51435 0x23c485802102be)))))) (q (q (q (q (q (w 0x144043809281a7 0x1f9402240878016 0x704051810481cb 0x240c0a2803b09c6) (w 0x9f43a080b70d4e 0x85c059800b0af2 0x316419380f08147 0x177c05187eb1692)) (q (w 0x542a486b90d8a 0x2c3f180e50fda 0x214c07d80d28147 0x1ab431b86c50bbe) (w 0x2c01985490d72 0x28c23b8543075a 0x3ac1b34087810e 0xfc4010884b05c6))) (q (q (w 0x150c03b80b31216 0x1b142ef800b0066 0x11dc2a686b90c6e 0x28c0438051075a) (w 0x1fc402240878016 0x116005808700ea 0x8b2043c48d0026 0x924051c22b06aa)) (q (w 0x177c362821702da 0x9f400585490d72 0x64c17a846a81a7 0x2c3f581b90b72) (w 0xee406987e10fda 0x21c00980510172 0x4e026805b0016 0x16c3e040e58dc6)))) (q (q (q (w 0x1f8c1dc804d01a6 0x62073c0e5010e 0x1f840c688ab07ca 0x9d430281bb0036) (w 0x212c010800d0146 0xee402680b3011e 0x18dc07387eb0fca 0x1ae4362816b0bbe)) (q (w 0x4c10b86ad10a6 0x3943f185490d6a 0x1992009c00b010e 0x2c0438013001e) (w 0x180442540a38dc6 0x104c27886c50696 0x267455686b90d5a 0x85c059854b0396))) (q (q (w 0x9f40058563173e 0x3c3f687e30fca 0x4c3e8800b010e 0x4fc56540e58146) (w 0x145c2b48a0b0c0a 0x2a1c50d809f0a2a 0x1f9405984e7106a 0x22fc357887501ca)) (q (w 0x214c0b58637011e 0x1ad43f182170d5a 0x3c3f686c50042 0x152c35c85df010e) (w 0x4c05187d10016 0x1c64069806c801f 0x200c1dc8075002e 0x13423f8abb016e))))) (q (q (q (q (w 0x1ae42ef83d50756 0x21c00780330a92 0xf7400540138016 0x5e00783d5008a) (w 0x46406b40138026 0x2c0198545066a 0x2dc17f4021809a 0x1bd40dd82290c0a)) (q (w 0x8405c83f1004a 0x2cc2a2824901d2 0x85c528880d0c6e 0x1f7c05d86c5008a) (w 0x152435c85df0026 0x5c03a804d0066 0x86005800f07aa 0x5c3ef84350015))) (q (q (w 0xf5400980450042 0x3e005800f0066 0x152408480e901d9 0x2c007854502fa) (w 0x1c40074013809a 0x82c0c481490016 0x15140be810d00c2 0x6407d85ff01f2)) (q (w 0x152435c86ad10a6 0x30c067800b001e 0x1bd200bc013009a 0x15140be810d00ce) (w 0x6407c8033001e 0x13400980c3019e 0x422009c00b002e 0x2cc09a814917a2)))) (q (q (q (w 0x152435c85df009a 0x5f4266800b001e 0x3ec35c86c50a8a 0x3c2a486ad10a6) (w 0x2c1ea80bb0016 0x63435840138026 0x13436587eb001a 0x4c2a486b90d8a)) (q (w 0x15140be82170016 0x3a006c00b001e 0x342a486b9003a 0x52409a400d8016) (w 0x9d4302813f1122 0x23c485816502fe 0x18dc05987e50fa2 0x1b140068bc10bbe))) (q (q (w 0x3c00985490d72 0x1ae4362884d0016 0x1aca005c00b0a92 0x62006ca73177a) (w 0x11442a7400f80ce 0x1c6c041401382ce 0x3640a9825108be 0x5e00584370756)) (q (w 0xeec17986130031 0x5643f7401d8a86 0x7400b85890ff2 0x10dc15285d305b2) (w 0x8600580330756 0x160c12a853d0051 0x16243fa40258016 0xa94010800b004a))))))) (q (q (q (q (q (q (w 0xa3c57440218016 0xa3c10840258016 0xf4c394800b004a 0x1240dc8295108e) (w 0x2c01082a501b2 0xa60058456804b 0xa43fa84270529 0x3640a982510dc2)) (q (w 0x31643ff40298016 0x1b8c07988131392 0x3435987cb073e 0x364014833f11b6) (w 0x94005826b00b6 0x3600582a50042 0xf9c0aa40218e2a 0x2c23b82c3095e))) (q (q (w 0x127c07486a2804b 0x1c32014c4e70d5a 0x79c0148b150a86 0x1c2c38c84270d3a) (w 0x1c2401987170756 0x8400585470092 0xa42a74045801a 0x2c12982b68053)) (q (w 0x12e4027831a8093 0x14f416180cd05de 0x14f4024404d8016 0x19e0708292809f) (w 0x3438980970e15 0x1c4a036c021008a 0x11ea006c045001a 0x2c46d8a310472)))) (q (q (q (w 0x11403681e2808b 0x2c9a006c021001a 0xb14112801907fa 0x5c2e984370e36) (w 0x2d200bc0d904a2 0x54c00b40218016 0x5e005809b0016 0x11638581fb0ded)) (q (w 0x1b60058021002e 0x42a038c11d0e19 0x64035819d00b2 0x88414c82cd03a2) (w 0x9040c682c509a6 0x36412882450dc2 0x2c0a9800d0af2 0x1b6371806c80b3))) (q (q (w 0xebc15f82e902a9 0x1cb2041c00b0586 0x10f43cc87ef03f6 0x21e00589a90a92) (w 0x64055801d1741 0x10dc27d83ab0776 0x7ec398401d8016 0x3400e80870fea)) (q (w 0x10a43e340878016 0x1b4c35382250e52 0x342bc80870fc2 0x2c06c806d0b36) (w 0x11438440878dc6 0x1f6438240458016 0x13bc0128ae71426 0x1c3431b882f0cba))))) (q (q (q (q (w 0x1abc35a89a9155a 0x1142a484910d72 0x15e4043870f0e26 0x1b400685630166) (w 0xec5af8486804b 0x54c0068579075a 0x16419f40458016 0x27d437a4017802e)) (q (w 0x47a02cc0330b7e 0x87410f892902c6 0x7c01b85190a3a 0x1b1403b834317c6) (w 0x1abc41786b90bfe 0x82c2a486ad117e 0x2743db8728806f 0x743f682f50dd2))) (q (q (w 0x1b4c353803700a2 0x16c06c80b900ea 0x3200ec00b001a 0x9400b801d00a6) (w 0x52c16e8850802f 0x9bc1d5809b086e 0x1edc398401d8016 0x2c36986f1186e)) (q (w 0x224353881318be 0x204c00e800b01b2 0x1c2c00bc025002e 0xde0418704803b) (w 0x1c5c01981a90e11 0x5d4034800280b7 0x5dc0e982ad0dae 0x11412d835109c6)))) (q (q (q (w 0x1c3423b83ad0076 0xdc0a9857900b6 0x9400e800b001a 0x1c22001c0170e26) (w 0x1c4c38b803300a6 0x9400680170006 0x5e00580668007 0x26c1be8b190031)) (q (w 0x17042ad401d8626 0x72012c00b0e2e 0x1244386401d8016 0x26c03f85c08067) (w 0x158c019855b0626 0x2400685790b36 0x13429e83ab002e 0xce0058003009e))) (q (q (w 0x15e4012801d0e15 0x13429e8017001a 0x1bda006c0030066 0x1e458c80190626) (w 0x134006801103f6 0xc2a2826f002e 0x46371800d8016 0x5e07982d70d55)) (q (w 0x954462818d0e69 0x89200ec00b0006 0x37c164842906e2 0x2c00183810b76) (w 0x78c00e87170dee 0xe008800d07aa 0x3600c807302f5 0x5c4054818b014d)))))) (q (q (q (q (q (w 0x1ac0d381a3051a 0x5cc05440118016 0x3403981510346 0x2c16280110032) (w 0xbb452c80a48023 0x763ff817900fa 0x139c24881670e6d 0x166c20187ff004b)) (q (w 0x2a2c2f280188067 0x91201bc00b01a2 0x116005800302de 0xa22026c1670281) (w 0x2c120405385f6 0x19e005824280b7 0x312034c00b0489 0x2c06a406b8016))) (q (q (w 0x1ce005822280db 0x53203bc00b0465 0x2c0ad40798016 0x1fe005828e80fb) (w 0x2a2041c00b0991 0x2c2b840878016 0x25e00581aa811f 0x160a04cc00b0131)) (q (w 0x2c05e409b8016 0x27e005862a813b 0x18ca051c00b1265 0x2c20b40a98016) (w 0x2d6005824e8157 0x1a8205bc00b0501 0x2c08040bd8016 0x10600580408187)))) (q (q (q (w 0x342062c00b04a9 0x2c2f240cd8016 0x3460058284819f 0x96a021c00b0085) (w 0x2c12940d38016 0x35e005815281ab 0xd7a06cc00b04a1 0x2c02340df8016)) (q (w 0x38600582c4808f 0xa5a013c00b004d 0x2c39e40e58016 0x2fe00580be81cf) (w 0x752064c00b0191 0x464006400b8016 0x35c06c80e1075e 0x4e00987f481d3))) (q (q (w 0x1d2075c0c5171d 0x4e02187f50026 0x3dc03588d70de9 0x41c3b1800e80d7) (w 0x8c461400f819a 0x5b400282470572 0x2844ef8185032e 0x334083800f00c2)) (q (w 0x1abc43a85ff0986 0x152435c86c50c2e 0x3144546400582ce 0x14940548023813e) (w 0x35c00183310106 0x77c053406181b2 0x442c580448107 0x35c06c803b075a))))) (q (q (q (q (w 0x292402f80348023 0xee1ac80cd1232 0x11600180d9017d 0x168202fc8590fc1) (w 0x1f6a050c56907ee 0xe403340bf83c2 0x3b600185250a52 0x35c06c80ab0e55)) (q (w 0x1f0c009844481df 0x164c141401387aa 0x125c2878569039a 0x1264248862f0d32) (w 0x3c6105804d09ce 0x3d6507813304c1 0x15440b081c9012d 0x28c4f840f793be))) (q (q (w 0x158428b8b0d0b2a 0x87c04e40f980fe 0x11e409987a70492 0x3e42cf85a109da) (w 0x3d407b806300ca 0x21d4362820b017a 0x197435688530d5e 0x1ae431b8ae70d6a)) (q (w 0x1fd42e187f10a96 0x4c07887ef0012 0xc3e980b30b36 0x1cac38580bd01de) (w 0x19fc0a1808c8027 0x284417088190f86 0x18dc43a882f10a6 0x1ab43f784e509de)))) (q (q (q (w 0x47455686b90d5e 0x170404d87f50a96 0x2cc38580130af2 0x1fc400187d30b36) (w 0x4e00187d300be 0xf243ed80290fa9 0x32c008405f8006 0x166c001870700be)) (q (w 0x24a008c0bd0026 0x85403340298052 0x57c0b98247010e 0x11c36284e50946) (w 0xb3c00d85490d72 0x34c01c8907056a 0x11dc2a180cb075a 0x35c2cd80030052))) (q (q (w 0x460088013017a 0x1bc406782dd07e5 0x6e38980d90792 0x4c05e801100aa) (w 0x9cc06680688023 0x20bc42982e10e5a 0x1ae435786ad0c6e 0x36406b811d0a92)) (q (w 0x13c00d801100e2 0x704277889c8073 0x2ab41bb83a90b3a 0x13541a884e30a9a) (w 0x1214383870f0e26 0x32c1d680d3008a 0x15e42b1803908ee 0x166c05980030022)))))))) (q (q (q (q (q (q (q (w 0x46009804f01ae 0xce02e80330e25 0xe638280b50f95 0x11e38680eb0ffd) (w 0x2cc07880330071 0x11c05e80110026 0xa60148013017a 0x1c94338803b0dc9)) (q (w 0x1ae431b8ae704e6 0x166c06587050a92 0xea019c0110026 0x11e373872715ee) (w 0xaa41e080a10181 0x25c0e28387060a 0x168a02ac4ef09da 0x1ab4429849f0266))) (q (q (w 0x154023870680bb 0x60c0c4816500ca 0x17427780970392 0x2b9c01f827301ea) (w 0x17fc43a88530cba 0x1ab435a86370d8a 0xc2a686b90d5e 0x82c009859b0166)) (q (w 0xa405e80330022 0x1fc01d86f08067 0x125a01fc009085e 0x2f12023c38509da) (w 0x214c416816113da 0x1c4c01f873080bf 0xa400480bd0066 0x11e43d340298026)))) (q (q (q (w 0x9340ab8c288067 0xfe31481bb161a 0xdec4f284d70119 0x20bc32e8ae70cfe) (w 0x131c277843d0c6e 0x26a435c86af0d6a 0x15142a48aad0b7e 0x15e4009859b0166)) (q (w 0x1c32031c0290022 0x18c3ff87c50086 0x4401485630922 0x2406587ca8087) (w 0x18c009859b0086 0x23c3b3884e8087 0xbc04080310192 0xc4c061810f1516))) (q (q (w 0x15e438680cd018a 0x1ffc39680430602 0xa42b180110922 0x8ba008c01300c6) (w 0x16fc37889f516ce 0x2439885790b36 0xa400980630022 0x19415c82e48023)) (q (w 0x193c321803f0002 0x2ab42258443098e 0x372000c1431352 0x12c01040298006) (w 0x3142017c0110052 0x1494546809f0b7a 0xebc06a80490abe 0x35c00187bf0fb6))))) (q (q (q (q (w 0x12429280228063 0x8e1d780d701aa 0x10e38980e50ce9 0x9bc01c81470046) (w 0xbc01880110006 0x14c44a40238026 0x4405f403187fe 0xa2017c02f0006)) (q (w 0x120403340298022 0x3345b18833063e 0x19e4272839700f6 0x2df4001805d03ee) (w 0x15243568853095e 0x25c0af8a2a80a7 0x1b143f280f500a6 0x1ae435688530bfe))) (q (q (w 0xc1ff82730a92 0x2b9c02f86610f82 0x1f8c10586b90c6e 0x8c2a486ad009a) (w 0x4c014804b0006 0xe8c06d40538022 0x160426a8a230906 0x13fc61f8277012a)) (q (w 0x12bc0298563155a 0x17c57387e308ee 0x1ab431b882f009a 0x152410586b90d5e) (w 0xa402587e50f82 0xa601180110166 0x9600180250535 0x175a029c35d0fd1)))) (q (q (q (w 0xda442183e3072e 0xc38980f30892 0x14c1d087ff095e 0xc01885630922) (w 0x440118029004a 0x1ec37640538026 0x1c3400480c501ce 0x124402980090e5a)) (q (w 0x8c01280310ac6 0x14e00880290006 0x14c3e580090f89 0x9401885630922) (w 0xc00880290046 0x35405480488047 0xc06b802f0662 0x2ba012c0230602))) (q (q (w 0x62403283050146 0x1eac1c38487028a 0x334217812f163e 0x82c18080030cf2) (w 0x1abc43a86b90bfe 0x9cc2a686b50cba 0x214c0af816516fa 0x11c35c863715ce)) (q (w 0x1a6c23b86b50cba 0xc2a686ad009a 0x87c0e4811e8053 0x91c0c189e900ca) (w 0x1ae42ff86c513be 0x19402a402f8a9a 0x3b40a280318312 0x127c13084e50946)))))) (q (q (q (q (q (w 0x1b1418080b30052 0x214c35788750bfe 0x11dc13986b50cba 0x57c009804d0d36) (w 0x18dc573802f02ca 0x1534356805f0d72 0xffc01280230416 0xfa014c0030022)) (q (w 0xfd4060864f024a 0x641c386a9124e 0x29c2978073163e 0x1f9405980d100ce) (w 0x1abc43a85ff0d8a 0x197402386ad009a 0x21452489190d6a 0x10bc09586e9016e))) (q (q (w 0x18dc573827307fe 0x82c066854d0d72 0x19e43e88023004a 0xfe00180110026) (w 0x158405180330b41 0x11f40c48b6300ca 0x2cc33c803f028a 0x214c35788750bfe)) (q (w 0x9cc35a865d008e 0x18dc573802f02ca 0x1534356805f0d72 0xffc01280230416) (w 0x1f9400987090052 0x4e00180110fa2 0x51424f82610061 0x1c24059803f0026)))) (q (q (q (w 0x59442985ff0d8a 0x1ab402f8ae7005e 0x1abc43a86b50cba 0x82c2a686b90c6e) (w 0x443e887e5004a 0x192400080230006 0x1b1443a882f009a 0x1ae435786ad0d6e)) (q (w 0xc3e887e90a9a 0x8c01280110166 0x45f780568003 0x1b8c14440018006) (w 0x1f6a000c0110002 0x32c0744011818e 0xc00a80b90e2e 0x1d43fa40138042))) (q (q (w 0x1c4c05680e88047 0x8400987cb1026 0x1fb2009c0010046 0x10a010c7e9002a) (w 0x4c02587cb07aa 0x4e00180010022 0x36406b80ab0175 0x400180150e2e)) (q (w 0x2a2c013800c804b 0x11405d80cd01ce 0x1c5c06c80e1004a 0x4001801501ae) (w 0x1fa2006c0130602 0x1e42006c00d0036 0x35c066805b042a 0x1143ff82d701b2))))) (q (q (q (q (w 0xf5433a8301028e 0x44006804b0026 0x12c38980010006 0x3400180010022) (w 0x73c0308716801b 0xc02781e30ab2 0x400680d50662 0x1c2c0448022801b)) (q (w 0x334035856a8027 0x1b140b386170176 0x152406586b900a2 0xc00080150172) (w 0x10ac345401b801a 0x19c143827305a2 0x18e424485330a62 0x1b403e82c7007a))) (q (q (w 0xb408c89cb0032 0x204c3e5801d0616 0x3410580010036 0x89c21780588037) (w 0xec03f85be803b 0x14401801d045e 0x2cc00a80bb0dea 0x6c00180010022)) (q (w 0x37c0484005801a 0x1bc007894f03e2 0x125411286f1071e 0x3345dd8019019a) (w 0x1234071830b08aa 0x3400987310602 0xea007c0011026 0x14dc1cd803700ee)))) (q (q (q (w 0x29411383b108d2 0xc2c2a081270056 0x1d9c22a8035000e 0x1cc422a803508ee) (w 0x14409800f0ffe 0x4009801b0602 0x5438b4005801a 0x1401040078e26)) (q (w 0x160018001000e 0x179c06f80830b9d 0x7c03c810701a2 0xd0c0c3807b028a) (w 0x9dc13f85c906d2 0x20144be841f0c42 0x59c00183d50416 0xf5417d8675019a))) (q (q (w 0x317a007c7cb0006 0x22c0f6831f06a6 0x14fc1cb807b1842 0xc1ea836915b6) (w 0x2b6c1138477095e 0x1ffc33a8477095e 0x12c40987cb001e 0x1c00283d50022)) (q (w 0x3400180010026 0x8742208898801f 0x206c1758c3f02c2 0x18d40a1897d0492) (w 0x21d4417882d1052 0xe842fb85f50b92 0x48a009c0f305f6 0x21d4417865d0af6))))))) (q (q (q (q (w 0x187431086c50a42 0x19fc09d83c30c96 0x82c1508c3f04ee 0xc0c103401582c2) (w 0x20b42a9865d0276 0x19400a862f0c6a 0xbec1d081890306 0x5600980f30416)) (q (w 0x179c0c3806500f1 0x50c44c860302c2 0xb4c43a882f0162 0x85436587910c3a) (w 0x30fc139827700ce 0x4c10582fb0542 0x4e0a280b3001a 0x57c10a800b0241))) (q (q (w 0x154c4be824905a2 0x344009862f105a 0x2cc0798015028a 0x5c3ff8477001a) (w 0x2014003800d019a 0x14007804b1026 0x19d400180010022 0xe001800507aa)) (q (w 0xc39580c30dd5 0x30c37a40058e16 0xc00087170e6a 0x1bdc31d8226800f) (w 0x1c02085bb026e 0x1600180050a7a 0x9cc39a80cd0131 0x14a40048803083e)))) (q (q (w 0x1f3a003c0c514fe 0x1c5c4018007002e 0x151413780090002 0x600680050006) (w 0x2b1c38680170071 0x42dd85390082 0x2400681e304de 0x280030a8a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h16 h27 h28 h32 h44 h52 h56 h58 h59 h64 h91 h108 h114 h120 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u15 Z780 15) 16) 32)
  have u12 := (R u32 (R u16 (R u15 Z783 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z785 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z787 15) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4152,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u56 Z1189 56),(R u101 Z2311 101),Z3517⟩,⟨Z190,Z1518,(R u114 Z2586 114),Z3774⟩,⟨Z599,Z1818,(R Z2856 u120 120),(R Z3926 u12 12)⟩,⟨Z992,Z2009,(R (R Z3179 u58 58) u64 64),Z4036⟩⟩,⟨⟨(R u1 Z39 1),(R u121 Z1268 121),Z2362,Z3577⟩,⟨Z406,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2641,Z3830⟩,⟨Z702,(R u37 Z1873 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3947 u14 14)⟩,⟨Z1038,(R u57 Z2067 57),(R (R (R Z3234 u31 31) u59 59) u64 64),Z4083⟩⟩,⟨⟨(R u1 Z90 1),(R Z1338 u122 122),(R u15 Z2395 15),Z3644⟩,⟨(R (R Z482 u12 12) u14 14),(R u114 Z1750 114),(R Z2698 u120 120),Z3874⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1910 37),(R u121 Z3037 121),Z3992⟩,⟨Z1076,(R (R Z2138 u44 44) u58 58),(R (R Z3314 u96 96) u120 120),Z4104⟩⟩,⟨⟨Z141,(R u21 Z1452 21),Z2464,Z3713⟩,⟨Z505,Z1787,(R u114 Z2798 114),(R Z3904 u8 8)⟩,⟨(R u27 Z941 27),(R u37 Z1961 37),Z3105,Z4014⟩,⟨(R u21 Z1130 21),(R (R Z2195 u44 44) u59 59),Z3341,(R Z4124 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4158,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u56 (R u32 Z1197 32) 56),(R u101 Z2320 101),Z3524⟩,⟨Z291,Z1536,(R (R u114 Z2592 114) u122 122),Z3789⟩,⟨(R (R Z614 u80 80) u108 108),(R Z1841 u52 52),(R u56 Z2869 56),(R Z3930 u12 12)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2033 u8 8) u48 48),Z3198,Z4040⟩⟩,⟨⟨Z61,Z1288,Z2368,Z3591⟩,⟨(R u65 Z437 65),(R u37 (R u1 Z1677 1) 37),Z2645,Z3841⟩,⟨(R Z719 u80 80),(R u101 Z1891 101),(R u121 Z2938 121),(R Z3951 u14 14)⟩,⟨(R u21 Z1046 21),(R u57 Z2080 57),Z3246,Z4089⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u15 Z2401 15),Z3658⟩,⟨Z491,(R u114 Z1755 114),(R u37 (R u21 Z2719 21) 37),Z3880⟩,⟨Z897,(R u101 Z1932 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3996⟩,⟨(R u21 Z1081 21),Z2152,Z3318,Z4109⟩⟩,⟨⟨Z173,(R u85 Z1481 85),(R (R Z2483 u80 80) u108 108),Z3719⟩,⟨Z512,Z1797,(R u56 Z2812 56),(R Z3908 u8 8)⟩,⟨Z946,(R u37 Z1972 37),(R u57 Z3117 57),Z4020⟩,⟨(R Z1154 u31 31),(R Z2217 u108 108),Z3491,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4165,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1230 u96 96) u120 120),Z2335,Z3564⟩,⟨Z336,Z1546,(R (R Z2616 u52 52) u59 59),Z3817⟩,⟨Z618,Z1845,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3935 u12 12)⟩,⟨Z1024,Z2048,(R Z3205 u122 122),Z4045⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1314 u28 28) u58 58),Z2372,Z3615⟩,⟨(R u65 Z447 65),(R u101 (R u65 Z1703 65) 101),(R u114 Z2677 114),Z3860⟩,⟨(R u16 (R u15 Z725 15) 16),(R u101 Z1896 101),(R u121 Z2942 121),(R Z3958 u14 14)⟩,⟨(R u85 Z1062 85),(R u121 Z2102 121),Z3261,Z4094⟩⟩,⟨⟨(R u65 Z117 65),Z1434,Z2411,Z3666⟩,⟨Z497,Z1765,(R u101 (R u85 Z2745 85) 101),Z3884⟩,⟨Z923,(R u101 Z1937 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4000 u48 48)⟩,⟨(R u85 Z1104 85),(R Z2168 u122 122),Z3327,Z4114⟩⟩,⟨⟨Z179,(R u85 Z1493 85),(R (R Z2487 u80 80) u108 108),Z3742⟩,⟨(R u15 Z530 15),Z1801,Z2823,(R Z3915 u8 8)⟩,⟨Z968,(R u101 Z1986 101),(R u121 Z3138 121),Z4024⟩,⟨(R u85 Z1166 85),(R Z2221 u108 108),Z3501,(R Z4135 u48 48)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1242 57),Z2356,Z3570⟩,⟨Z402,(R Z1550 u96 96),Z2625,Z3826⟩,⟨(R (R Z666 u69 69) u79 79),(R Z1866 u108 108),(R u57 Z2925 57),(R Z3941 u14 14)⟩,⟨Z1033,(R Z2058 u120 120),(R Z3210 u122 122),Z4079⟩⟩,⟨⟨(R u65 Z70 65),Z1326,Z2377,Z3620⟩,⟨Z469,Z1727,(R u114 Z2687 114),Z3864⟩,⟨(R u21 (R u1 Z847 1) 21),Z1905,(R u121 Z3026 121),Z3982⟩,⟨(R u85 Z1068 85),Z2117,Z3293,Z4100⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1441 u91 91) u96 96),Z2420,Z3690⟩,⟨Z501,Z1774,(R u56 Z2768 56),(R (R Z3896 u8 8) u14 14)⟩,⟨(R u114 Z928 114),Z1957,(R Z3100 u122 122),Z4008⟩,⟨(R u85 Z1109 85),Z2183,Z3335,Z4119⟩⟩,⟨⟨Z184,Z1507,(R u114 Z2568 114),Z3763⟩,⟨Z547,Z1811,Z2850,(R Z3920 u12 12)⟩,⟨(R Z983 u91 91),(R u101 Z1996 101),Z3158,Z4029⟩,⟨(R u85 Z1171 85),(R u37 Z2287 37),Z3510,(R Z4140 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4153,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u56 (R u32 Z1191 32) 56),(R u101 Z2313 101),Z3519⟩,⟨Z284,(R Z1525 u14 14),(R (R u114 Z2588 114) u122 122),Z3784⟩,⟨Z605,Z1825,Z2858,(R Z3927 u12 12)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2011,(R (R Z3180 u58 58) u64 64),Z4037⟩⟩,⟨⟨(R u1 Z43 1),(R u121 Z1271 121),Z2365,Z3578⟩,⟨(R u1 Z408 1),Z1659,Z2642,Z3832⟩,⟨Z705,(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121),(R Z3948 u14 14)⟩,⟨Z1039,(R u57 Z2070 57),(R (R (R Z3236 u31 31) u59 59) u64 64),Z4084⟩⟩,⟨⟨(R u1 Z91 1),(R Z1339 u122 122),(R u15 Z2398 15),Z3645⟩,⟨Z486,(R u114 Z1752 114),Z2700,Z3875⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1911 37),(R u121 Z3039 121),Z3993⟩,⟨(R u21 Z1077 21),(R (R Z2140 u44 44) u58 58),(R (R Z3315 u96 96) u120 120),(R Z4105 u48 48)⟩⟩,⟨⟨Z151,(R u21 Z1456 21),Z2469,Z3715⟩,⟨Z506,Z1788,(R Z2803 u120 120),(R Z3905 u8 8)⟩,⟨Z943,(R u37 Z1969 37),(R u57 Z3106 57),Z4015⟩,⟨(R u21 Z1133 21),(R Z2196 u59 59),Z3412,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4159,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u56 (R u32 Z1200 32) 56),(R u101 Z2322 101),Z3525⟩,⟨(R Z296 u69 69),Z1543,(R (R u114 Z2593 114) u122 122),Z3791⟩,⟨(R Z615 u108 108),(R (R Z1842 u44 44) u52 52),(R u56 Z2875 56),(R (R Z3931 u12 12) u48 48)⟩,⟨Z1017,Z2042,Z3199,(R Z4041 u48 48)⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1310 u28 28) u58 58),Z2369,Z3602⟩,⟨(R u65 Z440 65),(R u37 (R u1 Z1678 1) 37),Z2646,Z3854⟩,⟨(R Z720 u80 80),(R u101 Z1892 101),(R u121 Z2939 121),(R (R Z3952 u14 14) u48 48)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2093 121),Z3258,Z4090⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u15 Z2402 15),Z3661⟩,⟨Z492,(R u114 Z1757 114),(R u37 (R u21 Z2720 21) 37),Z3881⟩,⟨(R Z906 u50 50),(R u101 Z1933 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3997⟩,⟨(R u21 Z1083 21),(R (R Z2164 u108 108) u122 122),Z3321,Z4111⟩⟩,⟨⟨Z175,(R u85 Z1484 85),(R (R Z2484 u80 80) u108 108),Z3721⟩,⟨(R u27 (R u15 Z524 15) 27),Z1798,(R u56 Z2813 56),(R (R Z3909 u8 8) u48 48)⟩,⟨(R u27 Z954 27),(R u37 Z1974 37),(R u57 Z3118 57),Z4021⟩,⟨(R u85 Z1156 85),(R Z2218 u108 108),Z3495,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4166,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1232 u96 96) u120 120),Z2346,Z3566⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1547 u96 96),(R (R Z2618 u52 52) u59 59),Z3823⟩,⟨Z651,Z1848,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3937 u12 12)⟩,⟨Z1026,Z2050,(R Z3206 u122 122),Z4047⟩⟩,⟨⟨(R u65 Z67 65),Z1315,Z2373,Z3616⟩,⟨(R u65 Z449 65),(R u101 (R u65 Z1704 65) 101),Z2681,Z3861⟩,⟨(R u16 (R u15 Z731 15) 16),(R u101 Z1898 101),(R u121 Z2943 121),(R Z3959 u14 14)⟩,⟨(R u85 Z1064 85),(R u121 Z2106 121),Z3262,Z4097⟩⟩,⟨⟨(R u65 Z118 65),Z1435,Z2413,Z3668⟩,⟨Z498,Z1770,(R u101 (R u85 Z2746 85) 101),Z3885⟩,⟨(R u114 Z924 114),(R u101 Z1938 101),Z3083,Z4003⟩,⟨(R u85 Z1106 85),(R (R Z2169 u108 108) u122 122),Z3328,(R Z4115 u48 48)⟩⟩,⟨⟨Z181,Z1500,Z2488,Z3746⟩,⟨(R u27 (R u15 Z531 15) 27),Z1808,Z2824,(R Z3916 u8 8)⟩,⟨Z969,(R u101 Z1987 101),(R u121 Z3143 121),(R Z4025 u48 48)⟩,⟨(R u85 Z1167 85),Z2222,Z3505,(R Z4136 u48 48)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1245 57),Z2358,Z3572⟩,⟨(R Z403 u80 80),(R Z1552 u96 96),Z2626,Z3827⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1868 u108 108),(R u57 Z2926 57),(R Z3942 u14 14)⟩,⟨Z1035,(R Z2060 u120 120),Z3211,Z4080⟩⟩,⟨⟨(R u65 Z71 65),Z1328,Z2380,Z3632⟩,⟨Z479,(R Z1735 u50 50),(R u114 Z2688 114),Z3866⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),(R u121 Z3027 121),Z3983⟩,⟨(R u85 Z1069 85),Z2122,Z3296,Z4101⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1442 u91 91) u96 96),Z2425,Z3707⟩,⟨Z502,Z1775,(R Z2778 u50 50),(R Z3899 u8 8)⟩,⟨(R u114 Z929 114),Z1958,(R (R Z3101 u108 108) u122 122),Z4011⟩,⟨(R u85 Z1111 85),(R (R Z2191 u44 44) u59 59),Z3337,Z4121⟩⟩,⟨⟨Z185,(R u32 Z1511 32),(R u114 Z2579 114),Z3767⟩,⟨(R (R Z559 u79 79) u91 91),Z1813,Z2851,(R Z3921 u12 12)⟩,⟨(R Z988 u91 91),(R u101 Z1997 101),Z3167,Z4031⟩,⟨Z1180,(R u37 Z2290 37),Z3512,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4156,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u32 Z1193 32),(R u101 Z2316 101),Z3521⟩,⟨Z287,Z1532,(R (R u114 Z2589 114) u122 122),Z3786⟩,⟨(R Z612 u80 80),Z1831,(R u56 Z2862 56),(R Z3928 u12 12)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u56 Z2017 56),(R (R Z3181 u58 58) u64 64),Z4038⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1280 121),Z2366,Z3579⟩,⟨(R u1 Z414 1),(R u37 (R u1 Z1666 1) 37),Z2643,Z3833⟩,⟨Z715,(R u101 Z1889 101),(R u121 Z2936 121),(R Z3949 u14 14)⟩,⟨Z1040,(R u57 Z2074 57),(R (R Z3237 u31 31) u59 59),(R Z4085 u48 48)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1340 u122 122),Z2399,Z3652⟩,⟨Z488,Z1753,(R u37 (R u21 Z2710 21) 37),Z3876⟩,⟨Z883,(R u37 Z1913 37),Z3052,Z3994⟩,⟨(R u21 Z1078 21),(R (R Z2141 u44 44) u58 58),(R (R Z3316 u96 96) u120 120),Z4107⟩⟩,⟨⟨Z157,(R Z1470 u31 31),Z2475,Z3716⟩,⟨Z509,Z1791,Z2806,(R Z3906 u8 8)⟩,⟨(R u27 Z944 27),(R u37 Z1970 37),(R u57 Z3111 57),Z4016⟩,⟨(R u21 Z1141 21),Z2207,Z3418,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4160,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1214,Z2325,Z3540⟩,⟨(R Z298 u69 69),Z1544,Z2594,Z3792⟩,⟨(R (R Z616 u80 80) u108 108),(R (R Z1843 u44 44) u52 52),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3933 u12 12)⟩,⟨Z1020,Z2044,Z3200,Z4043⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1311 u28 28) u58 58),Z2370,Z3613⟩,⟨(R u65 Z443 65),(R u101 (R u65 Z1692 65) 101),(R u114 Z2675 114),Z3858⟩,⟨(R Z721 u80 80),(R u101 Z1894 101),(R u121 Z2940 121),(R Z3954 u14 14)⟩,⟨(R u85 Z1060 85),(R u121 Z2096 121),Z3259,Z4092⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R Z2403 u48 48),Z3663⟩,⟨Z495,(R u114 Z1758 114),(R u101 (R u85 Z2736 85) 101),Z3882⟩,⟨(R Z908 u50 50),(R u101 Z1934 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3998⟩,⟨(R u21 Z1085 21),(R (R Z2166 u108 108) u122 122),Z3322,Z4112⟩⟩,⟨⟨Z176,(R u85 Z1487 85),(R Z2485 u80 80),Z3722⟩,⟨(R u27 Z528 27),Z1799,(R u56 Z2814 56),(R Z3911 u8 8)⟩,⟨(R u27 Z956 27),Z1983,(R u121 Z3132 121),Z4022⟩,⟨(R u85 Z1158 85),(R Z2219 u108 108),Z3496,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4167,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1235,(R (R Z2351 u14 14) u48 48),Z3568⟩,⟨(R Z400 u80 80),(R Z1548 u96 96),(R (R Z2619 u52 52) u59 59),Z3824⟩,⟨Z654,Z1854,(R u57 Z2923 57),(R Z3938 u12 12)⟩,⟨Z1029,Z2052,(R Z3207 u122 122),Z4048⟩⟩,⟨⟨(R u65 Z68 65),Z1316,Z2374,Z3617⟩,⟨(R u65 Z450 65),Z1712,Z2682,Z3862⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1901 101),(R u121 Z2944 121),(R Z3960 u14 14)⟩,⟨(R u85 Z1065 85),(R u121 Z2109 121),Z3263,Z4098⟩⟩,⟨⟨(R u65 Z126 65),Z1436,Z2414,Z3670⟩,⟨Z499,Z1771,Z2753,Z3886⟩,⟨(R u114 Z925 114),(R u101 Z1939 101),Z3096,Z4004⟩,⟨(R u85 Z1107 85),Z2170,Z3331,Z4117⟩⟩,⟨⟨Z182,(R u32 Z1501 32),(R Z2511 u50 50),Z3752⟩,⟨(R u27 Z532 27),Z1809,Z2832,(R Z3917 u8 8)⟩,⟨Z972,(R u101 Z1988 101),(R u121 Z3144 121),Z4027⟩,⟨(R u85 Z1168 85),Z2276,Z3508,(R Z4138 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 (R u27 Z1248 27) 57),Z2359,Z3574⟩,⟨(R Z404 u80 80),(R (R (R Z1600 u79 79) u91 91) u96 96),Z2630,Z3828⟩,⟨(R Z669 u69 69),(R Z1869 u108 108),(R u57 Z2927 57),(R Z3943 u14 14)⟩,⟨Z1036,(R Z2061 u120 120),(R (R Z3232 u59 59) u64 64),Z4081⟩⟩,⟨⟨Z87,(R Z1336 u122 122),Z2382,Z3635⟩,⟨(R (R Z480 u12 12) u14 14),(R Z1737 u50 50),(R u114 Z2689 114),Z3868⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1907 37),(R u121 Z3028 121),Z3984⟩,⟨(R u85 Z1073 85),Z2124,Z3302,Z4102⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1445 u91 91) u96 96),(R Z2432 u79 79),Z3708⟩,⟨Z503,Z1782,(R u114 Z2796 114),(R Z3900 u8 8)⟩,⟨Z930,(R u37 Z1959 37),(R (R Z3102 u108 108) u122 122),Z4012⟩,⟨(R u85 Z1112 85),(R (R Z2193 u44 44) u59 59),Z3338,Z4122⟩⟩,⟨⟨Z186,(R u32 Z1513 32),(R u114 Z2580 114),Z3769⟩,⟨(R (R Z564 u79 79) u91 91),Z1814,(R Z2853 u120 120),(R Z3922 u12 12)⟩,⟨Z989,(R u101 Z1998 101),Z3168,Z4032⟩,⟨Z1182,(R u101 Z2304 101),Z3514,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4157,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u56 Z1195 56),(R u101 Z2317 101),Z3522⟩,⟨Z288,Z1533,(R (R u114 Z2591 114) u122 122),Z3787⟩,⟨(R (R Z613 u80 80) u108 108),(R (R Z1839 u44 44) u52 52),(R u56 Z2863 56),(R Z3929 u12 12)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u56 Z2023 56),(R (R Z3184 u58 58) u64 64),Z4039⟩⟩,⟨⟨(R u1 Z45 1),(R Z1282 u91 91),Z2367,Z3589⟩,⟨(R u65 Z434 65),(R u37 (R u1 Z1672 1) 37),Z2644,Z3835⟩,⟨(R Z718 u80 80),(R u101 Z1890 101),(R u121 Z2937 121),(R Z3950 u14 14)⟩,⟨Z1041,(R u57 Z2076 57),Z3245,(R Z4086 u48 48)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u15 Z2400 15),Z3656⟩,⟨Z489,(R u114 Z1754 114),(R u37 (R u21 Z2716 21) 37),Z3879⟩,⟨Z894,(R u37 Z1915 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3995⟩,⟨(R u21 Z1080 21),(R (R Z2143 u44 44) u58 58),Z3317,Z4108⟩⟩,⟨⟨Z172,(R u85 Z1475 85),(R Z2482 u108 108),Z3718⟩,⟨Z510,Z1796,(R u56 Z2811 56),(R Z3907 u8 8)⟩,⟨(R u27 Z945 27),(R u37 Z1971 37),(R u57 Z3112 57),Z4017⟩,⟨(R u21 Z1142 21),Z2215,Z3488,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4161,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1220,Z2329,Z3563⟩,⟨Z333,Z1545,(R (R Z2615 u52 52) u59 59),Z3816⟩,⟨(R (R Z617 u80 80) u108 108),(R (R Z1844 u44 44) u52 52),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3934 u12 12)⟩,⟨Z1023,Z2046,Z3204,Z4044⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1312 u28 28) u58 58),Z2371,Z3614⟩,⟨(R u65 Z446 65),(R u101 (R u65 Z1698 65) 101),(R u114 Z2676 114),Z3859⟩,⟨(R Z723 u80 80),(R u101 Z1895 101),(R u121 Z2941 121),(R Z3956 u14 14)⟩,⟨(R u85 Z1061 85),(R u121 Z2100 121),Z3260,Z4093⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R u27 Z1367 27) u31 31) u59 59),Z2409,Z3665⟩,⟨Z496,Z1760,(R u101 (R u85 Z2742 85) 101),Z3883⟩,⟨(R u114 Z922 114),(R u101 Z1936 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R Z3999 u48 48)⟩,⟨(R u85 Z1103 85),(R (R Z2167 u108 108) u122 122),Z3325,Z4113⟩⟩,⟨⟨Z178,(R u85 Z1490 85),(R (R Z2486 u80 80) u108 108),Z3724⟩,⟨(R u27 (R u15 Z529 15) 27),Z1800,(R u56 Z2815 56),(R Z3913 u8 8)⟩,⟨Z959,(R u101 Z1985 101),(R u121 Z3137 121),Z4023⟩,⟨(R u85 Z1159 85),(R Z2220 u108 108),Z3500,(R Z4134 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 (R u27 Z1239 27) 57),(R (R Z2353 u14 14) u48 48),Z3569⟩,⟨(R Z401 u80 80),(R Z1549 u96 96),(R Z2620 u59 59),Z3825⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1865 u108 108),(R u57 Z2924 57),(R Z3939 u12 12)⟩,⟨Z1031,Z2055,(R Z3209 u122 122),Z4049⟩⟩,⟨⟨(R u65 Z69 65),Z1325,Z2375,Z3619⟩,⟨Z459,Z1723,Z2683,Z3863⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),(R (R u121 Z2945 121) u122 122),Z3981⟩,⟨(R u85 Z1066 85),Z2112,Z3291,Z4099⟩⟩,⟨⟨(R u65 Z127 65),Z1440,Z2416,Z3680⟩,⟨Z500,Z1773,(R u56 Z2767 56),(R (R Z3895 u8 8) u12 12)⟩,⟨(R u114 Z927 114),(R u101 Z1941 101),(R (R Z3099 u108 108) u122 122),Z4007⟩,⟨(R u85 Z1108 85),Z2181,Z3333,Z4118⟩⟩,⟨⟨Z183,(R u32 Z1504 32),(R u121 (R u114 Z2516 114) 121),Z3756⟩,⟨Z542,Z1810,Z2849,(R (R Z3918 u12 12) u14 14)⟩,⟨Z981,(R u101 Z1995 101),Z3155,Z4028⟩,⟨(R u85 Z1170 85),(R u37 Z2278 37),Z3509,(R Z4139 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 (R u27 Z1251 27) 57),Z2361,Z3575⟩,⟨(R Z405 u80 80),(R u32 (R u16 Z1620 16) 32),Z2636,Z3829⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1870 u108 108),(R u57 Z2928 57),(R Z3944 u14 14)⟩,⟨Z1037,Z2064,(R (R (R Z3233 u31 31) u59 59) u64 64),Z4082⟩⟩,⟨⟨Z88,(R Z1337 u122 122),Z2394,Z3637⟩,⟨(R (R Z481 u12 12) u14 14),Z1749,Z2693,Z3873⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1908 37),(R u121 Z3036 121),Z3991⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2135,(R (R Z3312 u96 96) u120 120),Z4103⟩⟩,⟨⟨Z139,Z1447,(R Z2434 u79 79),Z3710⟩,⟨Z504,Z1785,(R u114 Z2797 114),(R Z3901 u8 8)⟩,⟨Z936,(R u37 Z1960 37),(R (R Z3104 u108 108) u122 122),Z4013⟩,⟨Z1129,(R (R Z2194 u44 44) u59 59),Z3339,Z4123⟩⟩,⟨⟨Z187,(R u32 Z1515 32),(R u114 Z2583 114),Z3773⟩,⟨Z594,Z1817,(R Z2855 u120 120),(R Z3923 u12 12)⟩,⟨Z990,(R u101 Z2000 101),Z3178,Z4033⟩,⟨(R u32 Z1187 32),(R u101 Z2310 101),Z3515,Z4151⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
