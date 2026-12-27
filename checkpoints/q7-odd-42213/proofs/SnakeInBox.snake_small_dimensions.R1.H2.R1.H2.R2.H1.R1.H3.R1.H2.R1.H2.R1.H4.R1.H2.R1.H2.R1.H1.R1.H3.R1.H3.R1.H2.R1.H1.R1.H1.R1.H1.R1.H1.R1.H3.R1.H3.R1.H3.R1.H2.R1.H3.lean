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
private def s2516497 : Store4 := (node (node (node (node (node (lf 548871) (lf 13490495621) (lf 3309861) (lf 548871)) (node (lf 7674638256168252850316) (lf 13893165199) (lf 3285391) (lf 7674638256168252850316)) (node (lf 1288047087359016974) (lf 6510338139) (lf 10469859356) (lf 1288047087359016974)) (node (lf 3154436111) (lf 69826438291503) (lf 13422755912) (lf 3154436111))) (node (node (lf 2483200005) (lf 127008023109831) (lf 3359031) (lf 2483200005)) (node (lf 46732801122309) (lf 114912724066449) (lf 3219847) (lf 46732801122309)) (node (lf 123705863905425) (lf 1843297) (lf 1335416) (lf 123705863905425)) (node (lf 483379) (lf 679987) (lf 14362312790) (lf 483379))) (node (node (lf 13355835527) (lf 647245) (lf 3178821) (lf 13355835527)) (node (lf 712727) (lf 52232641372183) (lf 9664225296) (lf 712727)) (node (lf 6912548903) (lf 1612349146651181126) (lf 1597492) (lf 6912548903)) (node (lf 4094124061) (lf 1711436586065559612) (lf 17047576702) (lf 4094124061))) (node (node (lf 110511187435657) (lf 6241755205) (lf 3424599) (lf 110511187435657)) (node (lf 828750302635262088) (lf 122060556427418) (lf 123155503644696) (lf 828750302635262088)) (node (lf 1433763) (lf 1007723) (lf 14362894422) (lf 1433763)) (node (lf 21475328048) (lf 3449251) (lf 21475328048) (lf 21475328048)))) (node (node (node (lf 1597573) (lf 56630151028807) (lf 3162411) (lf 1597573)) (node (lf 1812127763) (lf 5436465225) (lf 3482023) (lf 1812127763)) (node (lf 270365) (lf 6376087639) (lf 11275624488) (lf 270365)) (node (lf 16040452263) (lf 1144045712696983758) (lf 15033172052) (lf 16040452263))) (node (node (lf 11074084997) (lf 1646665) (lf 3522871) (lf 11074084997)) (node (lf 86321931657349) (lf 941365585509941392) (lf 3416479) (lf 86321931657349)) (node (lf 811043) (lf 12986944728738600452128) (lf 11274838056) (lf 811043)) (node (lf 1387137825643986964) (lf 3080313) (lf 15772418144) (lf 1387137825643986964))) (node (node (lf 22541666164743) (lf 12175328519692063703106) (lf 3227975) (lf 22541666164743)) (node (lf 1253401) (lf 12617996332616565440534) (lf 123154966773776) (lf 1253401)) (node (lf 127004935774343) (lf 130857454854310) (lf 15033172020) (lf 127004935774343)) (node (lf 4094074925) (lf 210015244730462) (lf 4094074925) (lf 4094074925))) (node (node (lf 112710479093893) (lf 15906513101) (lf 3277149) (lf 112710479093893)) (node (lf 119857237680274) (lf 53332555767885) (lf 10201563160) (lf 119857237680274)) (node (lf 1417261) (lf 8389501005) (lf 1925187) (lf 1417261)) (node (lf 1597507) (lf 3178761) (lf 1597507) (lf 1597507)))) (node (node (node (lf 1335443) (lf 56630687883271) (lf 3309867) (lf 1335443)) (node (lf 29138736029715) (lf 6510223437) (lf 3375481) (lf 29138736029715)) (node (lf 53328528777241) (lf 8523604047) (lf 1597603) (lf 53328528777241)) (node (lf 401453) (lf 202317522370640) (lf 983124) (lf 401453))) (node (node (lf 1543577607) (lf 1477220814650114056) (lf 3350935) (lf 1543577607)) (node (lf 204823) (lf 5704933395) (lf 3383707) (lf 204823)) (node (lf 29140078370853) (lf 1013431976714698912) (lf 117659019165736) (lf 29140078370853)) (node (lf 170427658059798) (lf 8389615707) (lf 15436021862) (lf 170427658059798))) (node (node (lf 84122371432583) (lf 1695939) (lf 3244363) (lf 84122371432583)) (node (lf 1261021641035644936) (lf 14430027926) (lf 139647641436176) (lf 1261021641035644936)) (node (lf 1333091880732508196) (lf 15638257833) (lf 983092) (lf 1333091880732508196)) (node (lf 8389107741) (lf 3162371) (lf 8389107741) (lf 8389107741))) (node (node (lf 113261375774854) (lf 6376005711) (lf 3408225) (lf 113261375774854)) (node (lf 51129505521685) (lf 68725718556749) (lf 10469408796) (lf 51129505521685)) (node (lf 4094009381) (lf 1957999) (lf 1597564) (lf 4094009381)) (node (lf 811075) (lf 3326229) (lf 811075) (lf 811075)))) (node (node (node (lf 872488965) (lf 127007486189767) (lf 3391797) (lf 872488965)) (node (lf 29138736029701) (lf 123709085573321) (lf 3473785) (lf 29138736029701)) (node (lf 6509830161) (lf 140202833862871) (lf 15033720928) (lf 6509830161)) (node (lf 97318390276241) (lf 1007715) (lf 126458199326806) (lf 97318390276241))) (node (node (lf 4765048839) (lf 1044949476249747652) (lf 3473729) (lf 4765048839)) (node (lf 5838675991) (lf 1531274456545771588) (lf 85771570872336) (lf 5838675991)) (node (lf 11342749829) (lf 13060772241828601151522) (lf 11275272232) (lf 11342749829)) (node (lf 11585104750433446281242) (lf 114248139091603012690067514) (lf 1925240) (lf 11585104750433446281242))) (node (node (lf 92919001325701) (lf 1679437) (lf 3391829) (lf 92919001325701)) (node (lf 720660063086346376) (lf 8255152219) (lf 10201096216) (lf 720660063086346376)) (node (lf 483373) (lf 1925227) (lf 13423370312) (lf 483373)) (node (lf 95509714816837451367415836) (lf 3293443) (lf 95509714816837451367415836) (lf 95509714816837451367415836))) (node (node (lf 82209907429036952849072136) (lf 14027448519) (lf 3228003) (lf 82209907429036952849072136)) (node (lf 8117414157133615890572) (lf 123709890977949) (lf 10469670940) (lf 8117414157133615890572)) (node (lf 1433647) (lf 8523735119) (lf 117661166649416) (lf 1433647)) (node (lf 46734412161093) (lf 3293467) (lf 46734412161093) (lf 46734412161093))))) (node (node (node (node (lf 9518817198302440767492) (lf 918844288368394372) (lf 3326245) (lf 9518817198302440767492)) (node (lf 7674638256168252850312) (lf 8781650092566125265038) (lf 3342703) (lf 7674638256168252850312)) (node (lf 1288081172622163982) (lf 6510338135) (lf 10469965852) (lf 1288081172622163982)) (node (lf 7449468967) (lf 110621361574202983892762670) (lf 13422788680) (lf 7449468967))) (node (node (lf 4630683653) (lf 118211393151111) (lf 3408183) (lf 4630683653)) (node (lf 83417800140907063963435012) (lf 123709085556881) (lf 3277179) (lf 83417800140907063963435012)) (node (lf 303139) (lf 53332689952801) (lf 1335420) (lf 303139)) (node (lf 417811) (lf 1666398938913718322) (lf 139652339056726) (lf 417811))) (node (node (lf 11208417415) (lf 647235) (lf 3293509) (lf 11208417415)) (node (lf 5838659591) (lf 1540282755446358086) (lf 13087408144) (lf 5838659591)) (node (lf 6912598055) (lf 1612349146651181094) (lf 13422362676) (lf 6912598055)) (node (lf 8389107771) (lf 1711436585126035516) (lf 1015928) (lf 8389107771))) (node (node (lf 110512261243017) (lf 7315497029) (lf 3490135) (lf 110512261243017)) (node (lf 1269787) (lf 1810525) (lf 126454038577176) (lf 1269787)) (node (lf 1532079) (lf 1941739) (lf 15033172035) (lf 1532079)) (node (lf 21475328032) (lf 3514795) (lf 21475328032) (lf 21475328032)))) (node (node (node (lf 1204359) (lf 56630687899719) (lf 3195179) (lf 1204359)) (node (lf 10134659219) (lf 6510223439) (lf 3359091) (lf 10134659219)) (node (lf 270361) (lf 8523604059) (lf 1335348) (lf 270361)) (node (lf 1450033) (lf 1144045712696787118) (lf 15435874388) (lf 1450033))) (node (node (lf 13221568645) (lf 44535120453701) (lf 3359035) (lf 13221568645)) (node (lf 1237015) (lf 1008921229322190992) (lf 3441021) (lf 1237015)) (node (lf 1351843) (lf 1585320401457250336) (lf 13087604776) (lf 1351843)) (node (lf 1387141674136010772) (lf 3080313) (lf 15033368672) (lf 1387141674136010772))) (node (node (lf 22541666164741) (lf 1695949) (lf 3342663) (lf 22541666164741)) (node (lf 18143619768341) (lf 14899929286) (lf 9664552976) (lf 18143619768341)) (node (lf 783718705347707014) (lf 127558852591782) (lf 15435874356) (lf 783718705347707014)) (node (lf 4094074909) (lf 210015244632158) (lf 4094074909) (lf 4094074909))) (node (node (lf 1171471) (lf 13758931085) (lf 3342685) (lf 1171471)) (node (lf 119859250946194) (lf 68725987057749) (lf 139648178307096) (lf 119859250946194)) (node (lf 3288703013) (lf 8389500973) (lf 983107) (lf 3288703013)) (node (lf 565315) (lf 3211535) (lf 565315) (lf 565315)))) (node (node (node (lf 1597587) (lf 98530627489893313900199942) (lf 3326251) (lf 1597587)) (node (lf 46730922074131) (lf 6510223433) (lf 3408249) (lf 46730922074131)) (node (lf 2214830097) (lf 123710025195735) (lf 13423108168) (lf 2214830097)) (node (lf 3288670225) (lf 202317522370608) (lf 1015892) (lf 3288670225))) (node (node (lf 2617319431) (lf 1477224663142154248) (lf 3375425) (lf 2617319431)) (node (lf 5838675991) (lf 51132995625029) (lf 3408255) (lf 5838675991)) (node (lf 29139809902597) (lf 1153045214564941984) (lf 123156577386536) (lf 29139809902597)) (node (lf 20804059158) (lf 8389615675) (lf 15436054630) (lf 20804059158))) (node (node (lf 92919001325703) (lf 1794255) (lf 3260747) (lf 92919001325703)) (node (lf 1261025489527685128) (lf 122060220711062) (lf 10939990040) (lf 1261025489527685128)) (node (lf 1333088032240467976) (lf 128108608430249) (lf 1015860) (lf 1333088032240467976)) (node (lf 68723570810925) (lf 3187075) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 26939175854089) (lf 7449747535) (lf 3490145) (lf 26939175854089)) (node (lf 88521223397517) (lf 68725718556701) (lf 10469531676) (lf 88521223397517)) (node (lf 7315234853) (lf 8523735143) (lf 17046683715) (lf 7315234853)) (node (lf 1614019) (lf 3375385) (lf 1614019) (lf 1614019)))) (node (node (node (lf 1409359877) (lf 127008023060679) (lf 3424565) (lf 1409359877)) (node (lf 46730922074117) (lf 114912858284177) (lf 3506553) (lf 46730922074117)) (node (lf 88521223381137) (lf 140202833862863) (lf 15436374118) (lf 88521223381137)) (node (lf 434227) (lf 1007699) (lf 14362173526) (lf 434227))) (node (node (lf 9597689991) (lf 936859236700815496) (lf 3506497) (lf 9597689991)) (node (lf 188435) (lf 1531274456545771540) (lf 10939924496) (lf 188435)) (node (lf 1368103) (lf 129757942939812) (lf 11275305000) (lf 1368103)) (node (lf 12685107355) (lf 68727731888189) (lf 1015915) (lf 12685107355))) (node (node (lf 110511187370117) (lf 5436448837) (lf 3424597) (lf 110511187370117)) (node (lf 828750302635278484) (lf 6376087635) (lf 109961363914776) (lf 828750302635278484)) (node (lf 10994736881380318609442) (lf 893035) (lf 688195) (lf 10994736881380318609442)) (node (lf 12685099180) (lf 3326211) (lf 12685099180) (lf 12685099180))) (node (node (lf 6493974569610265067656) (lf 16040730831) (lf 3342691) (lf 6493974569610265067656)) (node (lf 2214813719) (lf 123709890863261) (lf 117658213859356) (lf 2214813719)) (node (lf 3288719399) (lf 8523735087) (lf 123158724870216) (lf 3288719399)) (node (lf 46734143692805) (lf 3522847) (lf 46734143692805) (lf 46734143692805))))) (node (node (node (node (lf 1204357) (lf 1630279) (lf 3211559) (lf 1204357)) (node (lf 7674638256168252833928) (lf 1712209) (lf 3441009) (lf 7674638256168252833928)) (node (lf 1288081172622131214) (lf 6510338127) (lf 10469998620) (lf 1288081172622131214)) (node (lf 11142328842871013425166) (lf 140203773452495) (lf 139651399532616) (lf 11142328842871013425166))) (node (node (lf 4630814725) (lf 7896134315035445444742) (lf 3424567) (lf 4630814725)) (node (lf 83418980732527781374738436) (lf 123709085524113) (lf 3375485) (lf 83418980732527781374738436)) (node (lf 319523) (lf 1585320401457348688) (lf 17046986878) (lf 319523)) (node (lf 1387141674136125476) (lf 3080313) (lf 126458870415456) (lf 1387141674136125476))) (node (node (lf 13355901063) (lf 745551) (lf 3342661) (lf 13355901063)) (node (lf 118207768879251) (lf 1540282755446358038) (lf 9664364560) (lf 118207768879251)) (node (lf 6912532487) (lf 1612345298024710182) (lf 688180) (lf 6912532487)) (node (lf 68723570860085) (lf 2089087) (lf 17046683768) (lf 68723570860085))) (node (node (lf 86321394720901) (lf 7315628109) (lf 3539287) (lf 86321394720901)) (node (lf 10404369013426366930962) (lf 53332555817045) (lf 10201423896) (lf 10404369013426366930962)) (node (lf 1925295) (lf 1958123) (lf 15033983072) (lf 1925295)) (node (lf 21475229728) (lf 3547567) (lf 21475229728) (lf 21475229728)))) (node (node (node (lf 1335431) (lf 47833655336967) (lf 3244331) (lf 1335431)) (node (lf 10403111059) (lf 53331750395977) (lf 3391859) (lf 10403111059)) (node (lf 270353) (lf 6376054863) (lf 548899) (lf 270353)) (node (lf 3288719401) (lf 7449976913) (lf 876628) (lf 3288719401))) (node (node (lf 13221601413) (lf 40136939708425) (lf 3391803) (lf 13221601413)) (node (lf 1677910035) (lf 5839167571) (lf 3539325) (lf 1677910035)) (node (lf 1368227) (lf 1585320401323032608) (lf 109962437656616) (lf 1368227)) (node (lf 20804157478) (lf 3080313) (lf 15033401440) (lf 20804157478))) (node (node (lf 40134926082057) (lf 1679555) (lf 3490121) (lf 40134926082057)) (node (lf 18143619751945) (lf 122060220711062) (lf 9664659472) (lf 18143619751945)) (node (lf 1384489) (lf 130857387475110) (lf 876596) (lf 1384489)) (node (lf 8389107765) (lf 140203706269886) (lf 8389107765) (lf 8389107765))) (node (node (lf 9961593105863934074886) (lf 15906480269) (lf 3318163) (lf 9961593105863934074886)) (node (lf 1286173) (lf 53332555767837) (lf 10940022812) (lf 1286173)) (node (lf 4094042157) (lf 13429788191944845393964) (lf 1597560) (lf 4094042157)) (node (lf 581699) (lf 3457297) (lf 581699) (lf 581699)))) (node (node (node (lf 873787397950718084) (lf 98531217785703672605851654) (lf 3457327) (lf 873787397950718084)) (node (lf 46732801122323) (lf 5436416017) (lf 3424633) (lf 46732801122323)) (node (lf 6509830173) (lf 140202833862875) (lf 1335380) (lf 6509830173)) (node (lf 401449) (lf 202317522141232) (lf 17046683732) (lf 401449))) (node (node (lf 4764803079) (lf 1477224663142137864) (lf 3408193) (lf 4764803079)) (node (lf 1677910023) (lf 51132995624981) (lf 3441023) (lf 1677910023)) (node (lf 10773096719422698307588) (lf 1153045214564843680) (lf 126455112319016) (lf 10773096719422698307588)) (node (lf 1515688) (lf 8523833435) (lf 139653412798566) (lf 1515688))) (node (node (lf 110511187370119) (lf 1794243) (lf 3293515) (lf 110511187370119)) (node (lf 1261025489527668744) (lf 6376104027) (lf 92369177608216) (lf 1261025489527668744)) (node (lf 1333091880732508168) (lf 15638012073) (lf 17046683700) (lf 1333091880732508168)) (node (lf 68723570810909) (lf 3227907) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 44533509398543) (lf 6375989319) (lf 3514795) (lf 44533509398543)) (node (lf 8117288054694580748428) (lf 105180088500219139439820828) (lf 13087506460) (lf 8117288054694580748428)) (node (lf 15906349229) (lf 7449927759) (lf 17047249022) (lf 15906349229)) (node (lf 1630403) (lf 3408153) (lf 1630403) (lf 1630403)))) (node (node (node (lf 2483101701) (lf 118210990497927) (lf 3506485) (lf 2483101701)) (node (lf 46732801155093) (lf 123709085573265) (lf 3539321) (lf 46732801155093)) (node (lf 123705863938201) (lf 140202699612375) (lf 1925283) (lf 123705863938201)) (node (lf 3959857203) (lf 1007667) (lf 15772336214) (lf 3959857203))) (node (node (lf 11208302727) (lf 1044945627757707400) (lf 3522881) (lf 11208302727)) (node (lf 5838659603) (lf 1531270608053633044) (lf 92368640737296) (lf 5838659603)) (node (lf 3154452519) (lf 1892455) (lf 139649252048936) (lf 3154452519)) (node (lf 1548349) (lf 1711436586065690716) (lf 1925244) (lf 1548349))) (node (node (lf 110512261111941) (lf 6241787981) (lf 3490133) (lf 110512261111941)) (node (lf 828746454143238280) (lf 8255168603) (lf 10201235480) (lf 828746454143238280)) (node (lf 1433773) (lf 909419) (lf 1597524) (lf 1433773)) (node (lf 12819316910) (lf 3350935) (lf 12819316910) (lf 12819316910))) (node (node (lf 7674566190327676371080) (lf 14027448463) (lf 3359079) (lf 7674566190327676371080)) (node (lf 6375612439) (lf 1826911) (lf 123155772080156) (lf 6375612439)) (node (lf 3288719375) (lf 7449731119) (lf 126457259802696) (lf 3288719375)) (node (lf 11953832472922519257092) (lf 3178789) (lf 11953832472922519257092) (lf 11953832472922519257092))))) (node (node (node (node (lf 1335429) (lf 47834058006599) (lf 3522857) (lf 1335429)) (node (lf 1543675923) (lf 53331750412361) (lf 3457393) (lf 1543675923)) (node (lf 1318945) (lf 8523620447) (lf 139648446742556) (lf 1318945)) (node (lf 11745419407) (lf 140203773452463) (lf 14362001492) (lf 11745419407))) (node (node (lf 9463472261) (lf 8486430125394151096454) (lf 3506487) (lf 9463472261)) (node (lf 86321931657363) (lf 1008921229322191048) (lf 3391869) (lf 86321931657363)) (node (lf 417827) (lf 1585320401457348640) (lf 11274715176) (lf 417827)) (node (lf 1387141674136125460) (lf 3080313) (lf 15033262176) (lf 1387141674136125460))) (node (node (lf 1122313) (lf 745539) (lf 3211591) (lf 1122313)) (node (lf 118207768879239) (lf 1540278906820018198) (lf 117657408552976) (lf 118207768879239)) (node (lf 88859811084653856798556166) (lf 130857454854342) (lf 14362001460) (lf 88859811084653856798556166)) (node (lf 68723570860061) (lf 210015244730478) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 112710479126669) (lf 14027432133) (lf 3178845) (lf 112710479126669)) (node (lf 120409073885339) (lf 68725718605909) (lf 10201530392) (lf 120409073885339)) (node (lf 1925307) (lf 1941613) (lf 876611) (lf 1925307)) (node (lf 175925887369248) (lf 3383707) (lf 175925887369248) (lf 175925887369248)))) (node (node (node (lf 1597575) (lf 56630151012359) (lf 3260715) (lf 1597575)) (node (lf 1220629) (lf 5436448841) (lf 3252619) (lf 1220629)) (node (lf 794657) (lf 8523604055) (lf 1335363) (lf 794657)) (node (lf 401455) (lf 7449976881) (lf 1925204) (lf 401455))) (node (node (lf 7231862348606289805445) (lf 1477224663142154308) (lf 3277117) (lf 7231862348606289805445)) (node (lf 47830433718291) (lf 6107603027) (lf 3359103) (lf 47830433718291)) (node (lf 1351717) (lf 141302345474257) (lf 11274977320) (lf 1351717)) (node (lf 20804157462) (lf 8523849851) (lf 139653010145376) (lf 20804157462))) (node (node (lf 79790579942186610048679940) (lf 1794253) (lf 3162443) (lf 79790579942186610048679940)) (node (lf 1261025489527685140) (lf 14899929238) (lf 9664692240) (lf 1261025489527685140)) (node (lf 26940786663461) (lf 15638257865) (lf 1925172) (lf 26940786663461)) (node (lf 8389107757) (lf 2105598) (lf 8389107757) (lf 8389107757))) (node (node (lf 113809185431687) (lf 1695823) (lf 3375457) (lf 113809185431687)) (node (lf 33537319477269) (lf 68725987057693) (lf 92369446043676) (lf 33537319477269)) (node (lf 7315267629) (lf 130307833036972) (lf 1015875) (lf 7315267629)) (node (lf 680003) (lf 3178773) (lf 680003) (lf 680003)))) (node (node (node (lf 1089541) (lf 118211393167559) (lf 3375413) (lf 1089541)) (node (lf 46731190542357) (lf 6510223377) (lf 3449251) (lf 46731190542357)) (node (lf 6509830169) (lf 123710025162959) (lf 14362632278) (lf 6509830169)) (node (lf 401425) (lf 202317387923504) (lf 123159664394326) (lf 401425))) (node (node (lf 2617434119) (lf 114912455614661) (lf 3440961) (lf 2617434119)) (node (lf 47830433718279) (lf 51132995510293) (lf 3539327) (lf 47830433718279)) (node (lf 10773132750418740527108) (lf 1153045214430625952) (lf 11275165736) (lf 10773132750418740527108)) (node (lf 8254890043) (lf 8523833403) (lf 983147) (lf 8254890043))) (node (node (lf 84122371432581) (lf 1053962173398220994) (lf 3342667) (lf 84122371432581)) (node (lf 101715094462613) (lf 6241869907) (lf 10200973336) (lf 101715094462613)) (node (lf 1333091880732491784) (lf 128108541313192) (lf 13422362691) (lf 1333091880732491784)) (node (lf 68723570745373) (lf 3252619) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 82209907429036952849072140) (lf 7449862223) (lf 3539297) (lf 82209907429036952849072140)) (node (lf 8117414157133615939732) (lf 105181121531399715726917660) (lf 109961632350236) (lf 8117414157133615939732)) (node (lf 15906218125) (lf 7449927727) (lf 13422461000) (lf 15906218125)) (node (lf 1613893) (lf 3522841) (lf 1613893) (lf 1613893)))) (node (node (node (lf 4630585349) (lf 127007083520135) (lf 3522869) (lf 4630585349)) (node (lf 46732801187861) (lf 123709085556937) (lf 3187075) (lf 46732801187861)) (node (lf 123705863938193) (lf 140202699579599) (lf 983075) (lf 123705863938193)) (node (lf 3557187603) (lf 811059) (lf 14362280022) (lf 3557187603))) (node (node (lf 13355786375) (lf 1044949476249747592) (lf 3547567) (lf 13355786375)) (node (lf 188423) (lf 1531274456545656852) (lf 9664102416) (lf 188423)) (node (lf 2751782919) (lf 61029808136231) (lf 548916) (lf 2751782919)) (node (lf 4094124085) (lf 1711436586065690684) (lf 17046683755) (lf 4094124085))) (node (node (lf 92919001391241) (lf 7315529805) (lf 3359063) (lf 92919001391241)) (node (lf 828750302635278472) (lf 14967070875) (lf 117657945423896) (lf 828750302635278472)) (node (lf 1417379) (lf 876643) (lf 14362001475) (lf 1417379)) (node (lf 4094042145) (lf 3416479) (lf 4094042145) (lf 4094042145))) (node (node (lf 7674638247921714299016) (lf 16040714439) (lf 3309933) (lf 7674638247921714299016)) (node (lf 6375530511) (lf 69825498701915) (lf 126454307012636) (lf 6375530511)) (node (lf 7449485359) (lf 69826438291535) (lf 13422649416) (lf 7449485359)) (node (lf 13758963909) (lf 3227941) (lf 13758963909) (lf 13758963909))))))
set_option maxRecDepth 65536 in
private def p2516497 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78a1dcc3610771 0xebc1e445c78212 0x172e15682c48b93 0x17361de839b0571) (w 0x69a2e7c39b0791 0x174e0cd85d1813a 0x117a2eac31f0595 0x12c421045d78962)) (q (w 0x33c0d783f30843 0x129a1f9c09d0336 0xdcc1e345d98952 0x3e40dd80ea8bb7) (w 0xe740d740eb81ea 0x12d421385dd8792 0x118423183e107c6 0x177e1d082c488c3))) (q (q (w 0x3042f0c19b035d 0x179625884ae8bc7 0xab42f3c0c1058d 0xc5c10b82cc8bd3) (w 0x12bc25884908bd7 0x12a421a45ed8752 0x11be258846e8bdf 0xf9e1f3848b0745)) (q (w 0x1162245c421082d 0x11bc22f45f18952 0x11be10d834a88bf 0x10ec239c47508e5) (w 0x17d62f784188be7 0x116a2fbc21b05a1 0x87416645f9892e 0x17f625884328bf7)))) (q (q (q (w 0x6a22ffc1810359 0xf8c24d46018336 0x11b422a46038752 0x18160ad82490822) (w 0x104a303c21d0029 0x124a209c15b07ba 0xea4304c4190952 0x1062306c6010c17)) (q (w 0x15b400a460f8952 0x17f4257456d8a42 0x17f60fa8606895f 0x10de21b84970929) (w 0x18460f28607874e 0xaf4309c5f10925 0xc4c2fd46158752 0x11f6258847c8bf7))) (q (q (w 0xaf230bc3b50791 0x10440ad46198742 0x186e30983a48823 0x12aa2e7c5cf0589) (w 0x17bc253461d892e 0x187e05480e08bdf 0x792310c10f064d 0x125c2124623821e)) (q (w 0x123c1ea4425896a 0x1896001840d096b 0x189e096814d0295 0x92400184b508a1) (w 0x18a60cd81a4896b 0xf6a315c19b0359 0x43c19643db87ba 0x52e096814a87bb))))) (q (q (q (q (w 0x7f2316c47508c5 0x113c220c3d30882 0xebc1de462f8492 0x18ce1d783c08c63) (w 0x78a31ac2ad0585 0x18de0d385f58bea 0x118c1f184270bc5 0x18e61b583be88c7)) (q (w 0xefa23ac4750899 0xf941fb463b871e 0x17e62fc84aa87ef 0x11741e0839b0575) (w 0x10741f083e30956 0xf5400143e38836 0x116c15d43d587ae 0x69c25583a107c2))) (q (q (w 0xcea1ebc3e30782 0xf5a1f0c367025e 0xef220dc09d039a 0xf9420343bd84c6) (w 0x10761f28428880f 0x107a214c09d0c01 0x18940ad43e587ca 0xf8e1f181a6883f)) (q (w 0x73404e845b873a 0xa4c117441b8836 0x1036206815a88bb 0xf02228c4510491) (w 0x116425382b90736 0x122424343df87be 0x121e04e81a888b3 0x3e21f9c0b107e5)))) (q (q (q (w 0x2c40d944a780ca 0xfd62f883f48957 0xf4e1e983d10005 0xf46001844107a1) (w 0x6c2220c0b10361 0xe8416346258336 0x18fe04c80d48c7b 0x19060d3839d0781)) (q (w 0x1ec0418067054d 0x17cc19642a78236 0x15c03e45f383ca 0x75404f83e280fb) (w 0x17d62fa81a487c7 0x190e25484230c55 0x76a03ec06500f9 0x122c0d341bb8376))) (q (q (w 0x190e32184188917 0x34a322c2790661 0x10d40f046478216 0x10660d384190952) (w 0xf221f1c2f307c5 0xbcc15d4649861e 0x193618b82ca8c97 0xe2a327c3130595)) (q (w 0x125c242465184fe 0x125e18785c8890b 0xcca329c3990681 0x187a32ac31305f2) (w 0x187424a461f80b6 0xebc30ec3a50782 0x19662eb84908caf 0xab432dc3a5058a)))))) (q (q (q (q (q (w 0x197e2f685c88cbb 0x184e1d286130575 0x113201fc03f0695 0x186c325444d8c06) (w 0x198632c83a48c07 0xa331c34d06ad 0x12bc1e543db87b6 0x199624883a4895f)) (q (w 0x1252333c21f047d 0xc641674485890a 0x10f621f843c892b 0x18ba1fdc43f07f5) (w 0xd941c4443f86d2 0x89e0fa82268713 0x80a112c1f50449 0xd941c541f383e6))) (q (q (w 0xd8e1b1836e8407 0xdb21b7c3650ca1 0x4940a3436d86b6 0x7f60f581fc828f) (w 0x852109c1ed0425 0xd741c1421583da 0xce61af83388707 0x4da09ac1230269)) (q (w 0x46c03e41238246 0x4de06081b280fb 0xa1c5c35b087d 0x10240ad400387b2) (w 0x1026205815a87b3 0x6120adc40f02b5 0x10ac0dc4185882a 0x6e621681b88817)))) (q (q (q (w 0x922207c44f0491 0x1154124441588a6 0x92622b82488857 0xce2216c4790671) (w 0x12341d1433988f6 0xee625183b88747 0x6e2205c4b10815 0x12a41d141b98952)) (q (w 0xfb624483ec8747 0xf620c2c4890309 0x127c20743d9893e 0x10262508408881f) (w 0x11221ffc48f07fd 0x123c216443f891e 0x56e240815a885b 0xfe220ac4810829))) (q (q (w 0x11b422143f988da 0xe23680028887 0x100a215c46d0855 0x10c41f844038862) (w 0x946128801487e3 0x520f4c1e90029 0x93400a41f583ea 0x95612a8014849b)) (q (w 0x52218c52b0029 0x157400a44498ab2 0x114e2b88014889f 0x5222ac5750029) (w 0x159400a44578ac2 0x11e62a0801488db 0x5223dc4c30029 0x4c12b401589ea))))) (q (q (q (q (w 0x120628882568027 0x95a004c00904ad 0x1474240400f801e 0x7a628781e884af) (w 0x10b219cc1290671 0x142421841298252 0x10c62898448885b 0x114a224c515089d)) (q (w 0x149422a444f8a46 0x115628b845688a7 0x11e222bc51908d9 0x12ec23d446d8a16) (w 0x56276801488f3 0x79a1c5c1eb0715 0x734282447b8c0e 0x67420f44818396))) (q (q (w 0x4c2b64489833e 0x12362dc8009001e 0x6ba247c0c1035d 0x69a24fc4b7083a) (w 0x12860cd83a70c12 0x10de1d4843703c5 0x1842251c3730a95 0x181c2e344a9832e)) (q (w 0x66c24585e28963 0x12c60e884b08917 0xa541d28485072d 0x12ee0e585c6890b) (w 0x12d615882af0969 0x69a1fac3f5057d 0x130e30785f10c32 0xf521ebc45b07ad)))) (q (q (q (w 0xbfc30b445b815a 0xa2c148824885ff 0x13d6180832689db 0xe4a287c1a1083d) (w 0xdb2288c35b06ba 0x6ba1b6c42b08fe 0x144e056847f8346 0x10ba172c2e509e9)) (q (w 0xd120ecc1d902b6 0xc1c1e543458282 0xbf405585dc885f 0x6b227ac2cb05a2) (w 0x2ac167451d873a 0xa46148832c8a4b 0x14ae1ad835d0721 0x6ba22dc0b508b5))) (q (q (w 0xecc1e045418162 0x15760bf83c68ab3 0x15860f781eb0571 0x15720bfc17f0795) (w 0x6ca28ec17b0a3a 0x5b41e1456582f6 0x15660e185588ae3 0x15d6025809b01a9)) (q (w 0x12722eec2770681 0xedc1e4460987ee 0x186630483ac8c2f 0x8ca328c21b068d) (w 0x70c0f14669809a 0x15c60b785708387 0x7d2335c3b7078d 0x97c2e6466d8026))))))) (q (q (q (q (q (q (w 0x73c20f425b84b6 0x240078454883f 0x79222ac59d0026 0xfac03644af895e) (w 0x85c10e866c8cdf 0x10cc21081ae8cdb 0xd1c0c4814a8ce3 0xac11c46738696)) (q (w 0x8242ee402b847e 0x8e62b0855a8413 0x6b2109c0390425 0x5140d8423f8286) (w 0x1044206800308b6 0x7ac11785568bbb 0xc14195467583da 0x19e618e82ca8cef))) (q (q (w 0x158233dc4930751 0xe6c30e467d8c36 0x1a060e683be8cff 0x126a192c2930649) (w 0xa6419a468388e6 0x1a1e1d184b28d0b 0xcea309c2ad0c25 0xf401f468986ce)) (q (w 0xc9c22f82c4807b 0xe94341832a807f 0x15c07042c58526 0x117e1b983ca80af) (w 0x15c60e7857103cd 0x1a2e1d785ed078d 0x6bc28981430a1d 0xb6c15d450f8366)))) (q (q (q (w 0x2e416342db85aa 0x1852347c6610d1b 0x1a460f581ef013a 0xea4349c4210921) (w 0x1a5e0cd81af0d2b 0x33a34cc19b034d 0x25c08882ed07ea 0xbb62f882b88223)) (q (w 0x11721fac2eb0ac1 0xf1a22ec1eb03da 0x12cc25281e10c76 0x7341d183e7086a) (w 0xebc0f881ef0336 0xfd630d83f4894b 0xee22b0c3e70cc9 0x7b42f3415b82b6))) (q (q (w 0xa9433a43b983de 0x14942af45e7850a 0x127420e848f035e 0x15ac16f819b0752) (w 0x1cc33745258a7e 0x34c08081cf0812 0xfec0f181c30aca 0x127421e841d07ee)) (q (w 0x143412183a90c22 0x2c408580010ace 0x186e26c807381c6 0xee231dc0ab0d2d) (w 0x19961d484910bae 0xfd42ad466f8abe 0x8641a346758ac6 0x7042794219870a))))) (q (q (q (q (w 0x1fc041840901e6 0x1304036805f07d6 0x11cc195828500ea 0x143412183a90936) (w 0x5b40c580010ace 0x40c0be806b03c6 0x10f40f280e307f6 0x6842b04075821e)) (q (w 0x1b41f58409036e 0x5f403a85290326 0x78c0f2810302da 0x7bc121843d07f6) (w 0x7c400085670a1a 0xea2000c10f01c6 0x1d6000806d893a 0x6fc1d1817b02b5))) (q (q (w 0xfd429f819b0c56 0x10740f1816d0ab6 0x184424e8493087a 0x43c03a83070752) (w 0x7c42b3850d03de 0x15ca03ac563048e 0x1fe17e83190b92 0x3aa079c3170c89)) (q (w 0x3a4004806980d2 0x3cc0adc56903d2 0xc6424a82cb011a 0xb3c03f856e82fb) (w 0x13d4079815b011a 0x1274248841d0bca 0x1fe0be85730752 0x47427984b10add)))) (q (q (q (w 0x474074407f80fe 0x3ce08684a881d3 0x1fc0adc08f0c29 0x1fe2ad81eb03de) (w 0x5f60c9810d0c21 0x6de0f781ed058d 0x7ac0f680470461 0x1fc1dc855e8383)) (q (w 0x1d6330852500ea 0x1fe009800903d1 0x8ea0f4c2e30cf9 0x7a42ad42318402) (w 0x27c0d3407580ea 0x15bc03a861a83d3 0x127420e854080eb 0x762121c19b0752))) (q (q (w 0x107424741d982da 0xee614e8334848f 0xb221f5c19b0a81 0x19c40f142c988c6) (w 0x188227ac1cd08c7 0x64c0f2452585d6 0x186e0a0862a8c2b 0xc642af80c10591)) (q (w 0xb2617e81ef03da 0x15cc1d786870b91 0x7c40f782fd0592 0x66c1d142c98336) (w 0x15ce20e83ea8747 0xb3a03ac0750ad5 0xb32022c2cb008a 0x27415e42238446)))))) (q (q (q (q (q (w 0x69a322c1eb03de 0x113422e4661811e 0x1176332856a889b 0x7940f1818103b1) (w 0x12ac2a081010342 0x107421e85670a1a 0xfd4088864507f6 0xea424985f10ab6)) (q (w 0x15ac08b80e303d6 0x2c42b5806d09b2 0x56c06c40e389b2 0x1582080c1eb03de) (w 0xbf400041118336 0x11342ab821d059a 0x38c06383a9093a 0x15ac03a845d0abe))) (q (q (w 0x114337856a8003 0xb2429f40e385be 0x606063821d059a 0x19ba0ecc6950bc5) (w 0x15bc03984d90302 0x1d400085630ad6 0xea432c81b68303 0x6de05580c70abe)) (q (w 0x11d40e081010ab5 0x3a40db83a90936 0x155c03984d90016 0x15ac2b780e30302) (w 0x6000856300ea 0x8ea039c29f0661 0x78a03ac29f03fe 0x17ec00740e38216)))) (q (q (q (w 0x17942e440e98bd6 0x15a4007807e8203 0x606063822280ff 0x31c10e807501d1) (w 0x5dc1b1407580aa 0x7ac0f7815a81d3 0x65c0f0415b8ab6 0xc5c03f41b78982)) (q (w 0xbf4161855f0626 0x7b40db85e70662 0x19c0db407f83de 0x3d407b81bd00fe) (w 0xb8c04f84f3023a 0x175c23a8239057a 0x126c26c843d0be2 0x1a4424e84930922))) (q (q (w 0x40f581ef0752 0x60ad855b0a7e 0x12ea03fc31505c1 0x3de1d4849d087a) (w 0x18e20adc05b0461 0xa541ca41b7839e 0x42b541bd832e 0x70605581ae8003)) (q (w 0x15bc2b580010ce9 0x45608a81e28003 0x37a0f6c10f03c5 0x1794324422380aa) (w 0x7340f14231875e 0x2400984488473 0x92211dc58f001e 0xf6a14ac26505aa))))) (q (q (q (q (w 0x6ba161c0950142 0x12240d342c98bbe 0xab4059865a85bf 0x6940b983c285c3) (w 0xfd62ec860f03a6 0x5760ae816303b5 0x175c0d88039058d 0x30c24e8491083a)) (q (w 0x109c31685ca82c7 0xfa213c5e30182 0xc0c08782ad05d6 0x113630c80ce807f) (w 0x11761d4860901a9 0x49c09286950359 0x98c11741258a3e 0x98e21283c6824f))) (q (q (w 0x892192c2eb0649 0xa42112c34904fe 0x182c0d2427f85d2 0x109603180d88523) (w 0x18aa244c0c50bed 0x7c409444ab8d2a 0x7c60f883388253 0xa52074c26d01d1)) (q (w 0xd6c1b6426d86b6 0x96e178825a852b 0xce61d584c30925 0x192a1b6c12507a1) (w 0xe741d083c10bf2 0xe94341832c87a3 0x82e10582c68977 0x17c417883bd0571)))) (q (q (q (w 0x8c20f43bd8bb2 0x17c415d82b90782 0x28a20fc1250bb2 0x130609283d307de) (w 0x81c31a82710465 0x13ce0b5812289b3 0x1302017c0e9005d 0x143605c80bd0186)) (q (w 0x147e0bd81830729 0x193a2a0c1cf0781 0x112c10a455f8436 0x158e0ce85d08ac3) (w 0x159e151829d0011 0xc9a2b7c0b30c8d 0xf4a2c7c32b04ba 0x49425a43d3824a))) (q (q (w 0xf6e09283da896b 0xa1eac12507a9 0x4942084003824a 0x104e09284128823) (w 0xf62206c1250819 0x49420443d9824a 0x174609286048813 0x177222dc12508b5)) (q (w 0x49428745dd824a 0xb7e09282de8a1f 0x15b2092c1250585 0x1942161c0a70152) (w 0xc20845e7869e 0x17e609282488bef 0x17ee09a80030801 0x4c004800f08ad)))))))) (q (q (q (q (q (q (q (w 0xf6c12444578b52 0xe04131862a8c0b 0x5d407c42638286 0x119c17a417582ee) (w 0x842fd4177881e 0x190217ac1a5034e 0x176430782f3013e 0x7a60e581e888cf)) (q (w 0x18022fdc1f90c09 0x10fc10a4609811e 0x30432e443f88a2 0x37c04580e08c33) (w 0x18b61d785da8117 0x174231ac14102a9 0xf6c2b0463986d6 0x6c41d0868c8ac3))) (q (q (w 0x2a405381f48c83 0x1842322c11b01b2 0xc641e646478216 0x62c0f0436586ca) (w 0x6fc0e48412879b 0x11ee0b8847a8c93 0xf321ffc3ff0819 0x104c24143cd839a)) (q (w 0x192e1bb85d08907 0xbd2328c3af077d 0x186c0d381af010e 0x18ac0db81450336) (w 0xf9420e83af039a 0x18b425985d9096e 0x12ce04e84c2836f 0x89a24fc5df093d)))) (q (q (q (w 0x27419c40418082 0x177e15283308673 0x18b605780b707b5 0x5940b381dd06c9) (w 0x59e0c881e082cb 0xba419641dd839e 0xd960c785d085d3 0x2e401a80330c81)) (q (w 0x190601c83da806b 0x51e0a384090809 0x1242202c6530bb5 0xab41de42318462) (w 0x3c409281768ca7 0x9dc16a826d006e 0x12840d783c703c6 0x9940cd862b0b92))) (q (q (w 0xebc0e683bf0c66 0x10742ec85e50b7a 0x12742498491087a 0x153c2b48359074e) (w 0x7642a740f18b72 0x5942ce41778b72 0x16a407885c102ee 0x59613985d081e3)) (q (w 0xeb424e843d03d9 0x3c607885b902ef 0x784315814f0349 0x7b621e841d07ca) (w 0x153c07881cd0b79 0x7060cd81c081e3 0xf52132c1190c29 0x2dc06842738142))))) (q (q (q (q (w 0xe40aa43598092 0x9dc13883948a9f 0x184407781e084ef 0x32e065861081df) (w 0x544066847b0245 0xdb415c40cd82aa 0xe541c9825f04da 0xf6c20080cd067e)) (q (w 0xb1c13b82110006 0x101c15680cb0b96 0x175c24985f1093a 0x654049809b0922) (w 0x32e1d5849908b2 0xbda066c2d907cd 0xbda091c41508d2 0x1242a74151848a))) (q (q (w 0x55631683db058e 0xb9c108c3b10c39 0xb1c01c815284db 0xf6c27980b70092) (w 0x169a05bc40302aa 0x8b41b641538662 0x8b43174155803e 0xb1c0688275003e)) (q (w 0x9842e582db003f 0x9de15682bb057a 0xd8434042d98166 0x2e400f42f786b6) (w 0x7e0f585d70a9a 0xd841af819f07cd 0xb1c068827702aa 0x41c0a9824882ab)))) (q (q (q (w 0x19a406a828504e2 0xb04316836d009a 0x7ac1ac82fd015e 0xd642eb801f02aa) (w 0x9840f582e305b6 0xfdc15682bb057a 0x124424985f1093a 0xb841d5849b08ea)) (q (w 0x1240658214803f 0xb1c13a856f009a 0x2dc22583f70166 0x101c24885d70a7e) (w 0xab404983ab093a 0x7e00f82e1013a 0x12c2ba80fd01a1 0xfdc170801f0136))) (q (q (w 0xb8200fc3ab093a 0xb6200fc01f0606 0x12442eb849d07ee 0x149c04e85370a52) (w 0xeac24985f1003e 0x7ec1038604803f 0x12e0ca85108093 0x13600d802102ad)) (q (w 0x2be17882e708a1 0x102a059c24102a1 0x9841b640b781f6 0x1002065c2bb057a) (w 0x12421f40d18886 0x123c16381410346 0xab4060830d026e 0x107409b813f0096)))))) (q (q (q (q (q (w 0x116424885d7093a 0xaf413082db0932 0x124c2f882ad0576 0x2f423f40498756) (w 0x1260008048817b 0x65402680ef0981 0x4dc05e813f0002 0x1274203841d087a)) (q (w 0x18640ec80490756 0x3c4004401f803e 0x3e078800e8013 0x19b2009c0f10025) (w 0x3c403a404981e2 0x1d60788566809b 0x7a06ac1a107cd 0xecc06a401f829a))) (q (q (w 0x3be004846c81ab 0x3ba078c19b02c5 0xbd2077c013001e 0x4c216415187ea) (w 0x68420941538012 0x2540cd815082ab 0x28a078c1cd01e2 0x7341e140a3817a)) (q (w 0x58e1ce81a482a3 0x44c02784d903f9 0xf4c22283e903c6 0x143406181d107b6) (w 0x8b42878560809f 0x15042f882b9006a 0xd615682c70bb2 0x92425883f10145)))) (q (q (q (w 0x130401c81b28147 0x74428682c7017a 0x28e18680a304da 0x4dc05e8641058d) (w 0x123a061c2490182 0x13a089c653073a 0x9d4163868d010e 0x175c24e843d003e)) (q (w 0x8c24d84750922 0xe9424985f10572 0xe52027c613055a 0x143c0c185610456) (w 0x77c0d98039083e 0x9b42a0803501a6 0x28a01ac0c305ba 0xf9407840878192))) (q (q (w 0x124c2f882bb093a 0x2e401a40a3855a 0x135c02780930d1a 0x17c415d82b90046) (w 0x21c2ec8559055a 0x1074000801f0146 0x12442eb849d07ee 0xae4011849908b2)) (q (w 0x124c15685f10576 0x127420e8113074a 0x78200fc3a50926 0xd60d282f502d6) (w 0x13e0df81c90821 0x107400f85e30aa5 0x13ba00fc3a5093a 0x58c1e0408783a2))))) (q (q (q (q (w 0x28e156868e8127 0xe41ea809b04ed 0x17c42eb80bd0366 0x124c248841d07ee) (w 0x30405183ab093a 0x46c25484c88073 0xe4057409b820e 0x154c0518275003e)) (q (w 0x55201cc53f09ae 0x123c12481dd0a3e 0xcc4142830d026e 0x126421e841d08b2) (w 0x13c408e83ab093a 0xbac17982f10a92 0x7c16a82e305fa 0x7642a980390a7e))) (q (q (w 0xe60ec8554803f 0x32a00fc01f0c31 0x17c06c40a3804a 0x47409084b8815f) (w 0x28e05181aa8173 0x184205ec00f02a5 0x7ec2fd40c3831e 0x32e1bd83c68193)) (q (w 0x8ba078c1710269 0x153400f411384ba 0xd84156811082a7 0x7e0a9801f06be) (w 0xd22088c2250695 0xbc19d415386de 0x5561308122805f 0x12320b1c2f90919)))) (q (q (q (w 0xcea0b8c29d0546 0x30401f41d186c6 0x77e1b48638807f 0x81e17c82fb0025) (w 0x12320b1c2fb02c5 0x122a10ac3150636 0x1a22112c0e1011e 0xa7c246422b83ee)) (q (w 0x10f41f28034845b 0x9b601284c284bb 0x1742123c24708c9 0x170a13bc2f105ce) (w 0x17a201fc01f007e 0x65c0f24247848e 0x72409a41198232 0xaea0d4c1a70352))) (q (q (w 0x130a15cc2bd02aa 0x28e30785f10146 0x322147c28f0245 0x10c1a540c983d6) (w 0x54e0a9834a8087 0x174a005c00b0ce5 0x13a078c42901e2 0x66c0f440038006)) (q (w 0x13e0c7804e8583 0x692163c3750c95 0x2a425341318262 0xb660cd841885ab) (w 0x177a169c31d05a5 0x7bc25a42db8242 0xb7617983d083df 0x77a0aac1eb02a9))))))) (q (q (q (q (q (q (w 0xd7416341df86b6 0xb1e0ea846683d7 0xe0a170c10b09cd 0x25c27743038906) (w 0x63c209409789aa 0x99c0f941918322 0x6fc17a4237846e 0x13c0f2431582b2)) (q (w 0x6740d3404f83c6 0xcfe08b84368637 0x38a1acc1950c21 0x38e1d2849d087a) (w 0x41e983ef0149 0xd6e09e862a814b 0xd7e0ca81970979 0x3a1b1c2a90661))) (q (q (w 0x16aa133c26704f6 0x175c164436d83b2 0xeac24e8491083a 0x123c1d0820a8593) (w 0x127c2e7420b8182 0xd621bac0c108c2 0xc3c1ba4359821e 0xa8414d80bc861f)) (q (w 0xa8601983d48537 0xc521bac11f0bbd 0xc641654315833a 0xf46149852a8707) (w 0x1a021f3c3050651 0xe3c340436786ce 0xf942f284ad078e 0x66c0d382d9082e)))) (q (q (q (w 0x94c15442d9875e 0x67c05142a9849e 0xc5c34240a38742 0xe3e18b83b8833f) (w 0xd1e1c28221068d 0x6e069801b019d 0x1592067c1d30261 0x4c630883a90d26)) (q (w 0x34c0d080330bed 0x4c40d781b30036 0x127420e851307ee 0x7d4165401b8752) (w 0xecc1d881de8067 0x4c60e681e081a7 0xcea1dcc1cd034d 0x69c097839d06ce))) (q (q (w 0xa421b3c1cd0356 0x4b41a54291839a 0x95a1f4c5170436 0x142a12bc2fb05f2) (w 0x4412b8015058e 0x74200ac00d000e 0x5419882a3046e 0x4ac0af83190242)) (q (w 0xd2c0b0836f0442 0x11640de84790926 0xdc428a83a50932 0x1c008812d0692) (w 0x8ac1174015801a 0x146409582930722 0x126400a847508b2 0xd2c10283ad0936))))) (q (q (q (q (w 0x10c4096834906e2 0x148c008800d000e 0x3408840158a36 0x5628d8015025a) (w 0x142a088c2610225 0xd4421681950262 0x148c1d6849d087a 0x146c00680070022)) (q (w 0x7c2244015802a 0x441a783e90227 0x5428d800d000e 0x4ae0a084aa802b) (w 0x148a039c2fb00e5 0x10940da412d839a 0x2ac057415f81b6 0x107430d81af0a12))) (q (q (w 0xeac250849d011e 0x78c083810d08f2 0x134c290819b002a 0x142c008800d000e) (w 0x9ca00ac5210c0e 0x4b400a40af812a 0xac415d40158a16 0x17320b0c095025b)) (q (w 0xd020e8c1f906d2 0x180a109c3430426 0x191a115c2f30cfe 0x90c2364237832a) (w 0x44003856d002a 0x17b422f4007801a 0x460038032801b 0x12dc20e85e108d9)))) (q (q (q (w 0x114c16880ab0b92 0x113c00882fd0632 0x115a008c00703ea 0x94412a8011021e) (w 0xf02008c007049a 0x66c27a401585ce 0xb4412bc0ab0067 0x113c00881f508da)) (q (w 0xbc40e84011800e 0x1154089856c83a3 0x954128824d0022 0xc4c0224011800e) (w 0x69c05081348227 0x7d60df819d034a 0x24e30785d90125 0x79e0c9810d03cd))) (q (q (w 0x1ea126c1410c49 0x17d2128c08504fa 0x6540984255839a 0x10e021867284c3) (w 0xa42139c2210c99 0x6ec07c427d8336 0xa2414740f581ea 0x6ee30d85b281f3)) (q (w 0x1852084c1090c6d 0x96c25d428f821a 0x85c004425b85d6 0xa7407740498092) (w 0xbec03442178546 0x2a406c4069849e 0x19e40228226849f 0xa642af80ee8523)))))) (q (q (q (q (q (w 0xd0e10d82ca85cf 0x17521b4c4b109e1 0x1a241e1427984f2 0x11f42f2840486df) (w 0xf0e02482cc8723 0xd2a1f4c2050681 0x80c10d834f0312 0x5b40f241898712)) (q (w 0xe2608f83308407 0x1a2143c2870ced 0x1608e80050152 0xb6016826b03e5) (w 0x18fc04c801d0c19 0xf8c04f82dc80d3 0x154400f85468133 0x5bc1df41f38a8a))) (q (q (w 0x49a0b7c1cf03c2 0x1764088863104be 0xe9424d84750926 0x49e08d82d48223) (w 0xb9a0dbc4a5036d 0x75404c41cf853e 0x10ac06584108133 0x5441f080928197)) (q (w 0x7342ec81f7056e 0x3a40ba80f48127 0x5d61ef849281d3 0x18a2004c0090021) (w 0xf940e9865102e6 0x74e24985d9093a 0x11ba0eac28d05d1 0xc5c198425f869e)))) (q (q (q (w 0x74c1d4426b853a 0x9e613c833483a7 0x93a146c19b0c6d 0x1cc024424f80b6) (w 0xade00f85c280e7 0x32216ac1c907fd 0xafc15d82af0562 0x88e06382228193)) (q (w 0x3ba15dc0c50929 0x193a16ec1130302 0x18c2113c0ef044e 0x18f40d742e785c6) (w 0x89a174c4210bae 0x85c151829d0226 0x9a6134833a844f 0x152219ac3050ba1))) (q (q (w 0x18432243bf821e 0x2ac166821d843a 0x96c19a852487c3 0xcd608782e50386) (w 0x97a1f1c29307b9 0x15c419a43ef8276 0x14fc2a6855305d6 0x17c424e843d0a8a)) (q (w 0x126c23984930bb2 0x15442a480c30752 0x7440654335877e 0xc2c2f885d90bca) (w 0x12440e381d70622 0xe9432b865f0926 0x154429f854d0a86 0x1542065c2f3075e))))) (q (q (q (q (w 0x3cc2a841c786d2 0x77400d41d7897e 0xea424e843d0216 0x154429f854d0037) (w 0x5c15082328217 0x114327846d040a 0x68c0d08217081a 0x6bc0ee84bf0a3e)) (q (w 0x135c15d80f30366 0x107423a84590216 0x127424d8499087a 0x15340e78543074e) (w 0x7cc19a83190a7e 0x11614285510aaa 0x7cc19a82a5044d 0x42c07984be8217))) (q (q (w 0x1752022c551008a 0x3bc236807d0502 0x71c17d82f905ba 0xc6415d81210662) (w 0x3be2aa81f3066a 0x1534077801b09ad 0x75c02285510a7e 0x2ac24a40458aa6)) (q (w 0xcd42aa81f3008a 0x124417e8100808b 0x154c02283a70596 0x8c42a340ef8aa2) (w 0x1141d380ef0203 0xe9a077c5510aa6 0x40602285510202 0xa141c682e70661)))) (q (q (q (w 0x5b406a82768217 0x194431883970566 0x7ba0d1c37906f6 0x68406a81af0062) (w 0x8bc0fd81a303be 0x474094810b0466 0x12441bd833509ae 0x124c2ec849d083a)) (q (w 0x126422c849b08ea 0x13c432f82fd074e 0x14fc2a6837908a2 0x81402285510222) (w 0x2c400d403181de 0x32c18580310037 0x40410d85450a86 0x3bc29f854d0cbe))) (q (q (w 0x1a2c2a88045067a 0xc62a98551008a 0x8141d683910921 0x114251854b01de) (w 0x102018c5510062 0x7442e840418502 0x3f40e186110aba 0x127421e816f0be2)) (q (w 0xc4424985d9075e 0x12442f285c90616 0xef42e840458752 0x6cc1d081a10306) (w 0x10743458045035e 0xebc24e843d02de 0xc2c18884930bb2 0xea424885e50b92))))))))) (q (q (q (q (q (q (q (q (w 0xcac0b68164808b 0x5fc17f86170b1e 0x179423981e3085e 0x1274248849b087a) (w 0xd02065c10f0c22 0x6840dc40ef84ea 0x2fc0524101876e 0x18dc23180210176)) (q (w 0x6d2010c19b04aa 0x29606c80db00be 0x198a085c60b0ba5 0xadc2c941118296) (w 0x1a422d414b8b42 0x50c28e818482cb 0x18720a1c5ff0702 0xb3a0b6c1c50766))) (q (q (w 0x88c008416f863a 0xe601c85a282ff 0x68e27d801f09f1 0x6ce22a801f0475) (w 0x6e62cc801f0b15 0xf7a0e1c1bf0ac5 0xe7434040938126 0x73e1518336838f)) (q (w 0xee20e3c1c7034d 0x43c01041d78336 0x8342fc4021839a 0x91c2458309061a) (w 0x7be0cd8001084e 0xbac0e6809307ad 0x7ce06380108127 0x108c17881f905d9)))) (q (q (q (w 0x7be15685e303de 0x4220f6c19b03d9 0xb3a084c19b013e 0x31416741f383e6) (w 0xf433341f383e6 0x7ee13284c483f3 0xf610f803d0479 0x22043c0870a75)) (q (w 0x81c17c8009801e 0x4c004420785f6 0x4e08f81ce8013 0x4c32a838f0011) (w 0xa8c1c44013823e 0x8360df8146839f 0x54a10bc1bf0c6d 0xcf409d814702f2))) (q (q (w 0x5e614f800882a7 0xca111c1cd05b1 0xd9a058c1170162 0x7c298422783ee) (w 0x32a118c52f045f 0x12c427740cb860e 0x94c18e82908467 0x6162ff81848477)) (q (w 0x1832123c0c10065 0x6aa12ac0a10266 0xf9424980a104da 0xa640bc4265893a) (w 0x1954116833682f3 0x16420cfc19f02c6 0x17640e3422d85e6 0xe7c1a241c78c1e))))) (q (q (q (q (w 0x9e2136c47d035a 0x3ec0d742798632 0x4fc05f81b081f7 0x108421982608363) (w 0x60c25542818c36 0xa1606583a88307 0x10a148c5d906dd 0x14dc00d4043869e)) (q (w 0x6fc18d401b8a52 0xa860068538853f 0x43c19382eb0a75 0x14bc1d4849b08e6) (w 0x25c11542ad8a72 0x14ec29784ef010e 0x8ec13580bc810f 0x25e18c82db0242))) (q (q (w 0x8462e882770421 0xca00dc01b0a75 0x8ae24a80ab021a 0xc6416d8375010d) (w 0x27411384b2810f 0x25a113c5d9039a 0xd5c11384d5039e 0x127424984ef07ca)) (q (w 0x12f404383a50132 0xc6401885390456 0x14cc29d833d0a5e 0x21e150853d055a) (w 0x14c404bc01f0a71 0x21e29780870133 0x6e29c801b09a9 0x5bc05585e10061)))) (q (q (q (w 0xc640f9833100ea 0x127420e85c90a7a 0x48411884910bca 0x126c23983250a66) (w 0x14bc2968539074a 0x3cc29c40758036 0x18a203ac075097a 0x1d429d412182d6)) (q (w 0x26604c852e80eb 0x157c0bc81f90ce5 0xaaa0b5c21b069e 0xa6c13d802904d2) (w 0xa6100802b047a 0x10b401e826703f1 0x179c1a7800b0052 0x1d404c816b0436))) (q (q (w 0xb4a005c0870a6a 0x2c142853d0086 0x26410d816b0a66 0x21c29a853900ea) (w 0x19ea005c5290a6e 0x80c21b40298126 0xe6422382128087 0x1d633583c70812)) (q (w 0xb3c05586970061 0x2e29c800b05fa 0xe9424d847307c5 0x73401840878a72) (w 0x14bc005822e8127 0x8cc29c400b8a72 0x14dc02240998a76 0x14b429c852f0a52)))))) (q (q (q (q (q (w 0x25c29740458a76 0xdac0498210812f 0xd7c0de848506ee 0x11642948537097a) (w 0x2c17185590932 0x124c2f885d903a2 0xb2a049c52f074a 0x14d4049807d0082)) (q (w 0xaec216826f0a76 0x14e419783170302 0xbec17c80bd04f2 0x11429e811d0016) (w 0x14b404c80970a62 0x4440c382828083 0x8841a38385069a 0x14f413c832f0082))) (q (q (w 0x14c418b80450302 0xbe405e811d012e 0x6c005809905f6 0x18ac01b85e08083) (w 0x1160e68176806f 0x14cc17180870a59 0x322020c0410016 0xd94311407d815e)) (q (w 0x156424e843d0602 0x15c41d484930bb2 0x9c4191853b04b6 0x2c17185290a6e) (w 0x17642f8849d087a 0x188429783a90926 0x126c239800b05c6 0x2c17183dd0752)))) (q (q (q (w 0x14e41d4849b08e6 0xbec17c80bc810f 0x24e04385330016 0x17ac062815b0859) (w 0xbe404980490532 0x6c026809905f6 0x21c29980970a62 0x2e284800b0082)) (q (w 0x123200dc29301f1 0x66c01a40418626 0x1cc16640358002 0x561d880148093) (w 0x1ce05680b507a5 0xf9407883fd035e 0x21e1d4849d083a 0x89a049c21b0705))) (q (q (w 0x25e24e849307ca 0xea2043c19b010d 0x31c2b6409982ea 0x14c00540ad818a) (w 0x2d6244801080a7 0x131c266801f0989 0x17442768676817b 0x31608781c90c92)) (q (w 0xd0a064c2fb039d 0xd7418140f9863e 0x56e0e681c68223 0xada0acc15903e9) (w 0x664005416b83de 0x5e61a8800a82eb 0x2a0c3c3550015 0x17c005419986a6))))) (q (q (q (q (w 0x18e031800a80bf 0x2a02cc0590015 0x4e400541498292 0x2e02e800a8273) (w 0x8f202ec14d0369 0xf0c2c0414d80c6 0x6d6129824b0a42 0xba0dec28b07cd)) (q (w 0x102017c1390402 0xec0404041862e 0xfa4166403b810a 0xf1c05582fd0732) (w 0x127420e85e1001a 0xe9c24885e508fa 0x7240b3400d86e6 0x7e401580108103))) (q (q (w 0x179c1a7818904f6 0xfbc2d2402b8436 0x59e31d815e8273 0x6260a0842104d9) (w 0xa015c4890055 0x8c30041c78176 0x3f421b4023804a 0x73e1b68030804b)) (q (w 0x13a0c9c1930c69 0x754172804f8856 0x420eac10f050e 0x15fa029c05300b2) (w 0x73c2cb405987a2 0x6460c88248839f 0x127421e800103a9 0x7561d5849b08e6)))) (q (q (q (w 0xb940f7c1bf0189 0x15f421b823f04fe 0x10740cd800103aa 0x16424d8473093a) (w 0x43c1d5849908b2 0x754022859283ab 0xabc00d823483ab 0x183415f82bd003a)) (q (w 0xf9400080a10046 0x11d424985f1093a 0x103200dc3ab0936 0xf4c1ea83fd02b2) (w 0x5142f080810176 0x8fc21e80010c56 0xf940f4801b083a 0x8e0cd83ab093a))) (q (q (w 0x2040e680bb05e9 0x18ac01181450bc2 0x169c2c485a50af6 0x10f40cd800103aa) (w 0xeac24e83e5083a 0xbdc2dd40a18062 0x33616b80cc82b3 0xd631581450069)) (q (w 0x7560eb8095039a 0x8e2d985bb0045 0x41c0fac1c101b1 0x14c0eb808f0472) (w 0xf9420e843d0576 0xd20fcc3ad093a 0x80e0eb8035812a 0x10741f281f90372))))))) (q (q (q (q (q (q (w 0x7341d6849d087a 0x7d2011c0230142 0x107402984a1011e 0xb5407841f5893a) (w 0x13a400d81c30216 0x12741f282c10b76 0x10740cd823f075a 0x8c2d983ad093a)) (q (w 0x63c1be839481e3 0xff420783d90512 0x56c0d58173026a 0x138c0e8809d0386) (w 0x73400a85f10002 0x10f4101410b8bb2 0x73424e83e5083a 0x99408581d1875a))) (q (q (w 0xf9407882f7039a 0x126422c85d9093a 0x8e01183ad0926 0x15e415d811d03e9) (w 0x124c16384f7003e 0xd02078c1cd074e 0xe7c05181eb041e 0x6ac17881730716)) (q (w 0x106c19c815b034e 0x3c426d809d0386 0x12741f2855704ca 0x73400a849108fa) (w 0x15f41d384930bb2 0xc405080230b06 0x19c0378008802b 0x22011c03b0106)))) (q (q (q (w 0x2601182a3053a 0x364011c107086d 0x14c250808f0382 0xe9c24e841d0576) (w 0xec07184dc8077 0x1be0e685928077 0x54018803b8076 0x175c10540838142)) (q (w 0xe9c24e841d0922 0x20c2c3858b0aee 0x22c0bf4015802a 0x17f416840838c3e) (w 0x2ac0af824f014e 0x22e00a80070d2e 0xb940f184cb03dd 0x9fc24e843d01e6))) (q (q (w 0x8fc1d4849b08e6 0xea424e841d0336 0x22c08d81070002 0x22c02285b28117) (w 0x9fc0f781e2808b 0x8fc280810f05ca 0x66c00082c109fe 0x12741f2841d087a)) (q (w 0x1141d4849b08e6 0x23c0eb85ac808b 0xb0427e809b02ce 0x12741f28015008a) (w 0xa2c33b40458752 0x10f413f804f0117 0x11cc1728001093a 0x43c1d6804f8936))))) (q (q (q (q (w 0x2860cd81a88137 0x282051c4e50135 0xff41d4849d07ca 0x274034844d00e6) (w 0xfdc00080a3022e 0x1132039c3a9093a 0x12741fb800102ca 0xfac27040a18752)) (q (w 0xea424e841d00e6 0xf842674045808a 0x75c24080f30bc2 0x1ce18c80070d32) (w 0x474051c1c102bd 0x41c05140e38a0a 0x127420e843d0472 0x1cc04780e3075a))) (q (q (w 0x12741f282c1083a 0x11600a8045075a 0x5cc0fe80d10269 0x9940d584c305e2) (w 0x124c0e6841b02b6 0x1ce04e849d07ca 0x10f427181d509d1 0xeb424e83e5083a)) (q (w 0xeb424e841d07d6 0x8c0af4045808a 0x10740e084a1011e 0x8e03783a7093a) (w 0x177420680910141 0x1a419f81c9037e 0x137408b819b0186 0x127420e83f70046)))) (q (q (q (w 0x156c2c68015074e 0xec02285890b16 0x43c0274015808a 0x68a01dc59b0047) (w 0xd42504045823a 0x12741f2841d087a 0x7340a54035874e 0xac41d14035806a)) (q (w 0xd601a81b880d3 0xd2037c0730751 0x61c0174035802a 0x2460ec858680e7) (w 0x560188015006a 0x26424981f70521 0x16401140358752 0x1661d4849908b2))) (q (q (w 0x5ec01b80430419 0x18ac087862302ee 0xea424e841d087a 0xbd40e685ac8087) (w 0x2042f080370176 0xf9420e843d0336 0x41d4849d00b2 0xa415b803a80b3)) (q (w 0x2660e084948077 0x3d40b4803705e9 0xb6074833b005a 0xeb424e841d0131) (w 0xb8c016409980b2 0x198401a8095023a 0x7340eb84df025e 0x5e40a5809704fa)))))) (q (q (q (q (q (w 0x66c00f8001002a 0xf9416081a3083a 0x26402c83a9093a 0x53410080b4805b) (w 0x97c0a4821b0332 0x138401484e8806b 0x45c00e845c8053 0x42d6860d010e)) (q (w 0xd4014806f013a 0x5401681990452 0x540cc803a803b 0x7401683a9039e) (w 0x7fc03f81b2803b 0x364008833b011a 0x81c08e802f01d2 0x6940d1808f025e))) (q (q (w 0x66c03181e903ae 0x24c10c814b039a 0x540168199003a 0x43432280bc8053) (w 0x1c2e3828d0346 0x24c0a581cd00c6 0x362017c015043e 0xbc047809f008a)) (q (w 0x70403180150126 0x105c3078421086a 0x741a5821f0052 0xbe01680150332) (w 0x4ec0a486430051 0x52a014c015005e 0x54049822900de 0xb4049802909be)))) (q (q (q (w 0xc400e801f002a 0x5419e8042803b 0x7e400e85890b1a 0x7e00e85930122) (w 0x7c014c57309b9 0xc400e83a9093a 0x1164025809a803b 0x7e00e83a90932)) (q (w 0x107400f861b0b49 0xb600e83a9093a 0x2ac16682050311 0x12440168319049a) (w 0x741d5849d083a 0x10f413085b2805b 0x7401683ad093a 0xb409581b8805b))) (q (q (w 0x2bc16f402d803a 0x98400f85ac805f 0x741d6849d087a 0x10340f880d4803f) (w 0x1a640178125056a 0x4a403483d4805f 0xbc0e283bb081a 0x60c0c68184805f)) (q (w 0x127420e8499027a 0x103201dc19b075a 0x40b083d502da 0x12440d8803b005e) (w 0x124c2f88001083a 0x12741f280cf04aa 0x7b2017c19b075a 0x18ac09e85e1038e))))) (q (q (q (q (w 0xee0cd841d0362 0x5c00085bb00da 0x17640ac802e8087 0x7402183a70926) (w 0xc6401681f3067a 0x8dc274401f803e 0x121a021c01f003a 0x13942888441029e)) (q (w 0xf9422c802f0336 0xe9c24e8499083a 0x74016833d0086 0x10f4098401f803e) (w 0x52c0ca83ad093a 0x7200fc01f003a 0x7c018402d86b2 0xc640b78048803f))) (q (q (w 0x7c0168588805f 0xf41c38626805b 0x7fc2f3825f069e 0x7cc00b803a807b) (w 0xb418c855b0b1a 0x7400f83a7093a 0x7c1d3849d0052 0xa600f8592802f)) (q (w 0x5e00f80170a89 0xc2408881df0725 0x68409e814104ea 0x4dc0ee82e90592) (w 0x10f424880c1091e 0x126422c849d083a 0x156c1e28195074e 0x7c00b85870052)))) (q (q (q (w 0x10742f04017803a 0x5d403d401d893a 0xa6000803a803f 0xb14183804f0b29) (w 0x126422c83d1002e 0x224072402d875a 0x10e03581050206 0x11605380a908a5)) (q (w 0x15dc1d2857f0045 0xd741e3402d805a 0x43c016404986c2 0x12e0c183ca805b) (w 0xea027c0490195 0xdc001405984aa 0xe20e835b03da 0xa61d680290939))) (q (q (w 0x179424e80490005 0x67410b40038922 0xa9c1fd804280d3 0xc1402f847707f2) (w 0x1334062841104de 0x62c0cb818f0322 0x43c2db80ed0642 0x22c14a40438392)) (q (w 0x10ec22c8473072e 0x72402186230872 0xa4c11480690c6e 0x170a021c10f0336) (w 0xbac17780b10042 0x18c04140218b86 0x164417083f280bf 0x194008406989ce)))))))) (q (q (q (q (q (q (q (w 0x2608f82510012 0xb8c18c83cf0025 0x48a009c0210b56 0x17941e483b50b92) (w 0x794257843306f2 0x4c266810d032e 0xc6402085c504b2 0x3b42b585b705fa)) (q (w 0xf3a009c0210b56 0x4740098333078a 0xb8c01085ab00d2 0xb0c02e80568083) (w 0xcc40b8811303e6 0xaa40754057823a 0x3840f9805b004e 0x183c02e81d7011e))) (q (q (w 0x15c26681e7086a 0x171415d85c3039a 0x47400983310082 0xb8c01085ab00d2) (w 0x76c038801e804f 0x7cc093806502ba 0x5c403f811301ce 0x14c08e833104d6)) (q (w 0x95c06c401f8576 0x1334086828d011e 0x14c2e181cd003e 0x9c02085c50576) (w 0xb8c034811d0026 0x170a009c0210b56 0x4e0098503045a 0x1ca010c1cb0229)))) (q (q (q (w 0x1c10e400b8016 0x10600385fc804f 0x1642003c007005d 0x139c00985c30836) (w 0x1232032c02b005f 0x19407c8679007a 0x19618f81b4807b 0x1642035c1b70b85)) (q (w 0x1b628181cb0212 0x2bc12082450085 0x5140df840d00fa 0x2040f1823f0472) (w 0x16dc2b5819b0c56 0x17c423b841d087a 0xa4c087832d08e2 0x1b401780130b22))) (q (q (w 0x10e2d585810b62 0x10c0ca810f0be5 0x16042d580130526 0x1be03585c48087) (w 0x1dc124801907b5 0x2ec07f830100f2 0x6bc0de8329028a 0x10841f684730c56)) (q (w 0xa5c21984390876 0x43c0cd81970232 0x133401382d08033 0x5bc24682590032) (w 0x16dc2b5801300ca 0x66017806d0452 0x6405580330b85 0x16ac2d8806f021e))))) (q (q (q (q (w 0x2ec1ea40198086 0x1ac2d84027817e 0x43406484cc8087 0xb0c1468181001e) (w 0x3e036802f011e 0x133421983cd0011 0x140868421091a 0x2ac0568033035e)) (q (w 0x170c0e6800f01b2 0x8ec15d831900a6 0x4740cd80430b8a 0x26036802f0032) (w 0x3e2d882810b85 0xf3c0cf40098012 0x1b400c8009023a 0x35c0054033805e))) (q (q (w 0x17c0198007015a 0x1b400c8009023a 0x170a003c00f005e 0xcb423b843d0472) (w 0x16040098293021e 0x2fc0d740098b56 0x18cc256841d04ba 0xd8a005c1cd0336)) (q (w 0x58c002800f803e 0x171418c834703e6 0x15ac00981790016 0xbc036811d000e) (w 0x982005c0950012 0x660e686330bde 0x88a00fc2a90661 0x2e2e185910016)))) (q (q (q (w 0x141398163001d 0x2c2e2831903e6 0xbc036811d000e 0x884165400b8012) (w 0x15c00f400f8632 0x140078163091a 0x642e2831903e6 0x1c009800b0b86)) (q (w 0xbc0368009023a 0x1401a802e800b 0x86c01e4009800e 0x160048007000a) (w 0x1642003c26f01a5 0x26002859f007e 0x164415b81cd02d5 0x142cf85b70b02))) (q (q (w 0x54400383c08017 0x8541ba82e3040e 0x63c2e2808500ce 0x4c424b82a50316) (w 0x176421984b7099a 0x108c210841d021a 0xadc0e685e3048e 0x47400580630b22)) (q (w 0x142cf856b00da 0x1e00485ab00d2 0x167c266810d048d 0x892007c5c3000a) (w 0x1c002859f00ba 0x1b408e85c3039a 0x3c03080090b56 0x90c002c00b00d2)))))) (q (q (q (q (q (w 0x260ec8004800f 0x179406180fd0095 0x2e00283a50922 0x6fc08080fb03c5) (w 0x20401b800b028e 0x124c0cd81ad035e 0xe9424e841d087a 0x5c27584e5000a)) (q (w 0x13aa005c005000e 0x1426f8017001a 0x26004800b000e 0x1394000805909b9) (w 0x2400283ab093a 0xb42d74007800e 0x16d2004c005002e 0x5c2d7400b802e))) (q (q (w 0x4e00b85be801f 0x10742f080250791 0xe9c24885e5093a 0x4840f04019800a) (w 0xebc00c401f8392 0x41424019839a 0xb607b8004804b 0x1d41e5839901dd)) (q (w 0x1612017c049078e 0x5c2834033802e 0xd241b8866a806b 0x18ac01b813b02a6) (w 0x642d9403d803e 0xf201fc0050016 0x10741f285e50092 0xe9c24e8491087a)))) (q (q (q (w 0xfc0bc8005002e 0x54c05d8314807b 0x18ac04080370bc2 0x1400b80130002) (w 0x127421e841d07ca 0xf400581790756 0x4e19e800b800a 0xe2012c59b0049)) (q (w 0xc3c0028013002a 0x8e405b85e08073 0xdfc21e841d0422 0x1a2c24e849105e2) (w 0x41d481d30c3a 0x141d782630336 0x168c2cc859b039a 0x161c0028013002a))) (q (q (w 0x942d1403d8072 0x1400980150072 0x103405782b8804b 0xe641cd83b50412) (w 0x176c22f866b005e 0x166c000802506e6 0x11f424985f1007a 0x17940a1843d003e)) (q (w 0x12642cc819b0922 0x542d1841d006e 0x12741f282c10026 0xe42c380050752) (w 0x1794000804e8027 0x5600283a70922 0x5c1d385bf0045 0x5c00a8595000a))))) (q (q (q (q (w 0x340054023800a 0x112006c0050026 0x1400b815f009a 0xa7a012c007023a) (w 0x9c052840d011e 0x3cc040801b09a2 0x6bc05580250066 0x8fc2df843d0002)) (q (w 0x47420e800b0336 0xf942ca82c1006a 0x1c00b83a7093a 0x4c0068023001e) (w 0x7440024013800a 0x2c009800d0b2a 0x13fa005c005002e 0x6ea006c00b0c36))) (q (q (w 0xb3417e832705d6 0x29c05481fb0082 0x37c08380dd0236 0x4e005805d000e) (w 0x10f400980210019 0x126c239849d083a 0xaa006c005074e 0x340038005002e)) (q (w 0x4e055801c801b 0x3600283a7001a 0x542da819309a1 0x16c02a80110912) (w 0x1c006804700c2 0x5c1d3849d080e 0x4e2006c0050016 0x1074006862b0c36)))) (q (q (q (w 0x1400583a7093a 0x3400a8008801b 0x2cc06681548013 0xac409681f1057a) (w 0x11ac12a80af0006 0x6fc324840d0b12 0x64016813f03da 0x7c315835b0c36)) (q (w 0x400785a70336 0xf9420e843d0922 0xe9c24985f1093a 0xe00480050016) (w 0x1741d3801301b5 0xc08e80050016 0xa40054009800e 0x6540ab8133000a))) (q (q (w 0x47402e80df008e 0x440248407018e 0xe9c24e84910bca 0x29c05480050016) (w 0x360018009000e 0x37c0be805109a1 0x47400b800b00ba 0x2a400880c70006)) (q (w 0x340038009014e 0x182406d4009800a 0xa3c01d80b90266 0x10f40038001005a) (w 0x2c1d3849d07ca 0x107402e81c1000a 0x12442f28049093a 0xc002800b074e))))))) (q (q (w 0xc07b80348007 0xea001c009000a 0x103405786010266 0x18ac09f81ed037e) (w 0x42cd8587003e 0x10741ad83e5087a 0x2c00183a7093a 0x127420e85e3000a)) (w 0x188005074e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2516497 : (runProg 5 (evenMask 217) (s2516497,get4 s2516497 0) p2516497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  intro h15 h27 h28 h32 h44 h52 h56 h58 h59 h64 h91 h108 h114 h120 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2516497 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u114 Z1754 114),Z3495,(R u1 Z11 1)⟩,⟨Z403,(R u101 Z1997 101),Z3823,Z403⟩,⟨(R (R u15 Z745 15) u31 31),(R u15 Z2386 15),Z3955,(R (R u15 Z745 15) u31 31)⟩,⟨(R u21 Z1141 21),Z2824,(R Z4111 u124 124),(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z43 1),Z1808,Z3572,(R u1 Z43 1)⟩,⟨Z479,Z2050,Z3868,Z479⟩,⟨Z821,Z2435,(R Z4012 u124 124),Z821⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u57 Z2928 57),(R Z4131 u126 126),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u65 Z127 65),(R u37 Z1873 37),Z3632,(R u65 Z127 65)⟩,⟨(R u27 (R u15 Z531 15) 27),Z2188,Z3904,(R u27 (R u15 Z531 15) 27)⟩,⟨(R u27 Z945 27),(R (R Z2615 u52 52) u59 59),(R Z4037 u90 90),(R u27 Z945 27)⟩,⟨(R u32 Z1503 32),(R (R Z3181 u58 58) u64 64),Z4161,(R u32 Z1503 32)⟩⟩,⟨⟨Z185,(R u37 Z1910 37),Z3719,Z185⟩,⟨(R Z617 u108 108),(R (R Z2325 u105 105) u125 125),Z3931,(R Z617 u108 108)⟩,⟨(R u85 Z1065 85),(R u37 (R u21 Z2720 21) 37),Z4084,(R u85 Z1065 85)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z3333,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1771,Z3517,(R u65 Z23 65)⟩,⟨(R u1 Z417 1),(R u56 Z2017 56),Z3830,(R u1 Z417 1)⟩,⟨(R u32 (R u15 Z780 15) 32),(R u15 Z2395 15),Z3982,(R u32 (R u15 Z780 15) 32)⟩,⟨(R u85 Z1168 85),(R Z2853 u120 120),(R Z4115 u106 106),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1818,Z3579,(R u65 Z64 65)⟩,⟨Z496,(R Z2060 u120 120),Z3875,Z496⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2459 u64 64),Z4020,(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4136,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z149,(R u37 (R Z1888 u5 5) 37),Z3645,Z149⟩,⟨Z565,(R Z2196 u59 59),Z3909,Z565⟩,⟨Z972,(R (R Z2642 u113 113) u123 123),(R Z4041 u90 90),Z972⟩,⟨(R u32 Z1511 32),(R (R (R Z3234 u31 31) u59 59) u64 64),(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨Z291,(R u101 Z1934 101),Z3746,Z291⟩,⟨(R (R Z666 u69 69) u79 79),Z2340,(R Z3938 u126 126),(R (R Z666 u69 69) u79 79)⟩,⟨Z1076,(R u56 Z2767 56),Z4092,Z1076⟩,⟨Z1659,Z3351,Z1659,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1785,Z3524,(R u65 Z31 65)⟩,⟨Z462,(R u56 Z2025 56),Z3858,Z462⟩,⟨Z790,(R u15 Z2402 15),Z3992,Z790⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z4121 u106 106) u124 124),(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1842 u44 44) u52 52),Z3613,(R u1 Z90 1)⟩,⟨(R u27 (R u15 Z518 15) 27),(R u57 Z2074 57),Z3881,(R u27 (R u15 Z518 15) 27)⟩,⟨Z894,(R Z2483 u108 108),Z4024,Z894⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R u57 Z3111 57),(R Z4151 u124 124),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨Z172,(R u101 Z1894 101),Z3665,Z172⟩,⟨(R (R Z589 u28 28) u44 44),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3917,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u114 Z2677 114),(R (R Z4047 u90 90) u124 124),(R (R Z1011 u28 28) u52 52)⟩,⟨(R u32 Z1516 32),Z3317,(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u37 Z1960 37),Z3759,(R (R Z352 u69 69) u79 79)⟩,⟨Z684,Z2346,(R Z3944 u90 90),Z684⟩,⟨(R u21 Z1081 21),Z2806,(R Z4100 u126 126),(R u21 Z1081 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3420,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1797,Z3564,(R u1 Z36 1)⟩,⟨Z473,Z2042,Z3862,Z473⟩,⟨(R u32 Z797 32),Z2414,Z4000,(R u32 Z797 32)⟩,⟨Z1220,(R u57 Z2923 57),Z4126,Z1220⟩⟩,⟨⟨(R u1 Z104 1),(R Z1865 u108 108),Z3617,(R u1 Z104 1)⟩,⟨(R u27 Z522 27),(R (R Z2138 u44 44) u58 58),Z3896,(R u27 Z522 27)⟩,⟨(R u114 Z925 114),(R Z2511 u50 50),(R Z4031 u124 124),(R u114 Z925 114)⟩,⟨(R Z1470 u31 31),Z3129,(R Z4157 u124 124),(R Z1470 u31 31)⟩⟩,⟨⟨Z181,Z1905,Z3708,Z181⟩,⟨(R Z613 u108 108),(R u37 Z2284 37),Z3926,(R Z613 u108 108)⟩,⟨(R u21 Z1046 21),Z2700,Z4080,(R u21 Z1046 21)⟩,⟨Z1525,Z3325,Z1525,Z1525⟩⟩,⟨⟨Z378,(R u101 Z1985 101),Z3769,Z378⟩,⟨Z723,Z2359,(R Z3950 u106 106),Z723⟩,⟨Z1129,(R u56 Z2814 56),Z4104,Z1129⟩,⟨Z1723,Z3447,Z1723,Z1723⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1760 u106 106),Z3496,(R (R u1 Z18 1) u5 5)⟩,⟨Z404,Z2009,Z3825,Z404⟩,⟨(R (R u15 Z748 15) u31 31),(R u15 Z2389 15),(R Z3958 u124 124),(R (R u15 Z748 15) u31 31)⟩,⟨(R u21 Z1142 21),Z2832,(R Z4112 u126 126),(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z44 1),Z1809,Z3574,(R u1 Z44 1)⟩,⟨Z480,Z2052,Z3870,Z480⟩,⟨(R u21 (R u1 Z836 1) 21),Z2444,(R Z4014 u126 126),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4132,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u65 Z128 65),(R u37 Z1878 37),Z3639,(R u65 Z128 65)⟩,⟨(R u27 Z532 27),(R (R Z2191 u44 44) u59 59),Z3905,(R u27 Z532 27)⟩,⟨(R u27 Z954 27),(R (R Z2616 u52 52) u59 59),(R Z4038 u90 90),(R u27 Z954 27)⟩,⟨(R u32 Z1504 32),(R (R Z3184 u58 58) u64 64),(R (R Z4165 u124 124) u126 126),(R u32 Z1504 32)⟩⟩,⟨⟨Z187,(R u37 Z1911 37),Z3722,Z187⟩,⟨Z618,Z2329,Z3933,Z618⟩,⟨(R u85 Z1066 85),(R u101 (R u85 Z2736 85) 101),Z4085,(R u85 Z1066 85)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z3337,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1773,Z3519,(R u65 Z25 65)⟩,⟨(R u65 Z434 65),(R u56 Z2019 56),Z3833,(R u65 Z434 65)⟩,⟨(R u32 (R u15 Z783 15) 32),(R u15 Z2398 15),(R Z3984 u90 90),(R u32 (R u15 Z783 15) 32)⟩,⟨Z1182,(R Z2856 u120 120),(R Z4117 u106 106),Z1182⟩⟩,⟨⟨(R u65 Z65 65),Z1819,Z3589,(R u65 Z65 65)⟩,⟨Z512,(R Z2061 u120 120),Z3876,Z512⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2460 u44 44) u64 64),Z4021,(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z4138 u124 124),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z155,(R u101 Z1889 101),Z3651,Z155⟩,⟨Z566,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3912,Z566⟩,⟨(R Z983 u91 91),(R (R Z2644 u113 113) u123 123),(R Z4043 u90 90),(R Z983 u91 91)⟩,⟨(R u32 Z1512 32),(R (R (R Z3236 u31 31) u59 59) u64 64),(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨Z300,(R u101 Z1938 101),Z3749,Z300⟩,⟨(R (R Z670 u69 69) u79 79),Z2341,Z3939,(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1077 21),(R u56 Z2768 56),(R Z4097 u124 124),(R u21 Z1077 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3384,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1787,Z3525,(R u65 Z32 65)⟩,⟨Z463,(R u56 Z2028 56),Z3859,Z463⟩,⟨(R u32 Z791 32),Z2409,Z3994,(R u32 Z791 32)⟩,⟨(R u32 Z1199 32),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R Z4122 u106 106) u126 126),(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1843 u44 44) u52 52),Z3614,(R u1 Z91 1)⟩,⟨(R u15 Z519 15),Z2122,Z3882,(R u15 Z519 15)⟩,⟨Z897,(R Z2484 u108 108),Z4025,Z897⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u57 Z3112 57),(R Z4152 u126 126),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z175,(R u101 Z1895 101),Z3666,Z175⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z2222 u105 105) u123 123),Z3921,(R (R Z590 u28 28) u44 44)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2683,(R (R Z4048 u90 90) u126 126),(R (R Z1013 u28 28) u52 52)⟩,⟨Z1518,Z3318,Z1518,Z1518⟩⟩,⟨⟨Z359,(R u37 Z1961 37),Z3762,Z359⟩,⟨Z699,Z2348,Z3947,Z699⟩,⟨(R u21 Z1083 21),(R u56 Z2811 56),Z4101,(R u21 Z1083 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3432,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1799,Z3566,(R u1 Z37 1)⟩,⟨Z474,Z2044,Z3863,Z474⟩,⟨Z814,Z2416,Z4004,Z814⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u57 Z2924 57),Z4127,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1866 u108 108),Z3618,(R u65 Z115 65)⟩,⟨(R u27 (R u15 Z524 15) 27),(R (R Z2140 u44 44) u58 58),Z3899,(R u27 (R u15 Z524 15) 27)⟩,⟨Z936,(R u114 (R Z2590 u113 113) 114),(R Z4032 u126 126),Z936⟩,⟨(R u85 Z1481 85),Z3168,(R Z4158 u126 126),(R u85 Z1481 85)⟩⟩,⟨⟨Z182,(R u37 Z1906 37),Z3710,Z182⟩,⟨(R Z614 u108 108),(R u37 Z2287 37),Z3928,(R Z614 u108 108)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 (R u21 Z2710 21) 37),(R Z4081 u106 106),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),Z3327,(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩⟩,⟨⟨Z400,(R u101 Z1987 101),Z3774,Z400⟩,⟨(R u15 Z725 15),Z2370,Z3951,(R u15 Z725 15)⟩,⟨(R u21 Z1130 21),(R u56 Z2815 56),Z4105,(R u21 Z1130 21)⟩,⟨Z1727,Z3467,Z1727,Z1727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1765,Z3500,(R u65 Z21 65)⟩,⟨Z405,Z2011,Z3828,Z405⟩,⟨(R (R u15 Z749 15) u31 31),(R u15 Z2391 15),(R Z3959 u126 126),(R (R u15 Z749 15) u31 31)⟩,⟨(R Z1154 u31 31),Z2849,Z4113,(R Z1154 u31 31)⟩⟩,⟨⟨(R u1 Z45 1),Z1813,Z3575,(R u1 Z45 1)⟩,⟨Z481,Z2055,Z3873,Z481⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2456 u44 44) u64 64),Z4016,(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4134,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1879 37),Z3641,(R u65 Z129 65)⟩,⟨Z542,(R (R Z2193 u44 44) u59 59),(R Z3907 u106 106),Z542⟩,⟨(R u27 Z956 27),(R (R Z2618 u52 52) u59 59),(R (R Z4039 u90 90) u106 106),(R u27 Z956 27)⟩,⟨Z1507,Z3211,(R Z4166 u124 124),Z1507⟩⟩,⟨⟨Z284,(R u37 Z1913 37),Z3724,Z284⟩,⟨(R Z643 u5 5),Z2330,Z3934,(R Z643 u5 5)⟩,⟨(R u85 Z1068 85),(R u101 (R u85 Z2742 85) 101),Z4086,(R u85 Z1068 85)⟩,⟨(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z3339,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1774,Z3521,(R u65 Z26 65)⟩,⟨(R u65 Z443 65),Z2022,Z3835,(R u65 Z443 65)⟩,⟨(R u32 (R u15 Z785 15) 32),(R u15 Z2400 15),Z3989,(R u32 (R u15 Z785 15) 32)⟩,⟨(R u56 Z1189 56),(R u56 Z2862 56),(R Z4118 u106 106),(R u56 Z1189 56)⟩⟩,⟨⟨(R u65 Z68 65),Z1822,Z3591,(R u65 Z68 65)⟩,⟨(R u27 Z515 27),(R u57 Z2067 57),Z3879,(R u27 Z515 27)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2461 u44 44) u64 64),Z4022,(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R Z4139 u126 126),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z161,(R u101 Z1890 101),Z3658,Z161⟩,⟨Z576,(R (R Z2218 u105 105) u108 108),(R Z3915 u124 124),Z576⟩,⟨Z989,(R (R Z2646 u113 113) u123 123),(R Z4044 u90 90),Z989⟩,⟨(R u32 Z1513 32),(R (R Z3263 u123 123) u125 125),(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨(R Z323 u5 5),(R u101 Z1941 101),Z3756,(R Z323 u5 5)⟩,⟨Z671,Z2342,Z3942,Z671⟩,⟨(R u21 Z1078 21),(R Z2778 u50 50),(R Z4098 u124 124),(R u21 Z1078 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3395,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1788,Z3540,(R (R u65 Z34 65) u69 69)⟩,⟨Z469,(R u56 Z2030 56),Z3860,Z469⟩,⟨(R u32 Z793 32),Z2411,(R Z3996 u106 106),(R u32 Z793 32)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z4123 u106 106),(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1844 u44 44) u52 52),Z3615,(R u1 Z92 1)⟩,⟨(R u27 Z520 27),Z2124,Z3883,(R u27 Z520 27)⟩,⟨(R Z906 u50 50),(R Z2486 u108 108),Z4027,(R Z906 u50 50)⟩,⟨(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R u57 Z3117 57),Z4153,(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124)⟩⟩,⟨⟨Z176,(R u101 Z1898 101),Z3668,Z176⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z2278 37),Z3922,(R (R Z591 u28 28) u44 44)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u114 Z2689 114),(R Z4049 u90 90),(R (R Z1014 u28 28) u52 52)⟩,⟨Z1519,Z3321,Z1519,Z1519⟩⟩,⟨⟨Z363,(R u37 Z1969 37),Z3763,Z363⟩,⟨Z719,Z2351,Z3948,Z719⟩,⟨(R u85 Z1111 85),(R u56 Z2812 56),Z4102,(R u85 Z1111 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3433,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1800,Z3569,(R u1 Z38 1)⟩,⟨Z475,Z2046,Z3864,Z475⟩,⟨Z816,Z2420,Z4008,Z816⟩,⟨(R u57 Z1242 57),(R u57 Z2925 57),Z4128,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1868 u108 108),Z3619,(R u65 Z117 65)⟩,⟨(R u27 Z528 27),(R (R Z2141 u44 44) u58 58),Z3900,(R u27 Z528 27)⟩,⟨(R u27 Z941 27),Z2594,Z4033,(R u27 Z941 27)⟩,⟨Z1500,(R (R Z3179 u58 58) u64 64),(R Z4159 u126 126),Z1500⟩⟩,⟨⟨Z183,(R u37 Z1907 37),Z3713,Z183⟩,⟨(R Z615 u108 108),(R u37 Z2290 37),(R Z3929 u106 106),(R Z615 u108 108)⟩,⟨(R u85 Z1060 85),(R u37 (R u21 Z2716 21) 37),(R Z4082 u106 106),(R u85 Z1060 85)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z3328,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩⟩,⟨⟨Z401,(R u101 Z1988 101),Z3784,Z401⟩,⟨(R u15 Z731 15),Z2382,Z3952,(R u15 Z731 15)⟩,⟨(R u21 Z1132 21),(R u56 Z2816 56),Z4107,(R u21 Z1132 21)⟩,⟨(R Z1735 u50 50),Z3488,(R Z1735 u50 50),(R Z1735 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1770,Z3515,(R u65 Z22 65)⟩,⟨(R u1 Z408 1),Z2016,Z3829,(R u1 Z408 1)⟩,⟨Z777,(R u15 Z2392 15),Z3960,Z777⟩,⟨(R u85 Z1167 85),Z2850,(R Z4114 u106 106),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z62 65),Z1814,Z3578,(R u65 Z62 65)⟩,⟨Z486,(R Z2058 u120 120),Z3874,Z486⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2458 u44 44) u64 64),(R Z4017 u90 90),(R u21 (R u1 Z847 1) 21)⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4135,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z141,(R u37 Z1882 37),Z3644,Z141⟩,⟨Z547,(R (R Z2194 u44 44) u59 59),Z3908,Z547⟩,⟨Z959,(R (R Z2641 u113 113) u123 123),(R Z4040 u90 90),Z959⟩,⟨Z1510,(R (R (R Z3233 u31 31) u59 59) u64 64),Z1510,Z1510⟩⟩,⟨⟨Z288,(R u101 Z1932 101),Z3742,Z288⟩,⟨Z654,Z2335,(R Z3937 u124 124),Z654⟩,⟨(R u85 Z1073 85),Z2753,Z4091,(R u85 Z1073 85)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z3341,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1784,Z3522,(R u65 Z27 65)⟩,⟨Z459,(R u56 Z2023 56),Z3854,Z459⟩,⟨(R u32 (R u15 Z787 15) 32),(R u15 Z2401 15),Z3991,(R u32 (R u15 Z787 15) 32)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u56 Z2863 56),(R Z4119 u106 106),(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z87,(R (R Z1839 u44 44) u52 52),Z3602,Z87⟩,⟨Z516,(R u57 Z2070 57),Z3880,Z516⟩,⟨Z883,Z2475,(R Z4023 u106 106),Z883⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u57 Z3106 57),Z4140,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z162,(R u101 Z1891 101),Z3661,Z162⟩,⟨(R (R Z588 u28 28) u44 44),(R (R (R Z2219 u105 105) u108 108) u123 123),(R Z3916 u126 126),(R (R Z588 u28 28) u44 44)⟩,⟨Z990,(R u114 Z2676 114),(R Z4045 u90 90),Z990⟩,⟨(R u32 Z1515 32),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨Z333,Z1958,Z3758,Z333⟩,⟨Z683,Z2345,Z3943,Z683⟩,⟨(R u21 Z1080 21),(R (R Z2803 u120 120) u126 126),(R Z4099 u126 126),(R u21 Z1080 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3412,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨Z35,Z1796,Z3563,Z35⟩,⟨Z472,(R u56 Z2031 56),Z3861,Z472⟩,⟨(R u32 Z796 32),Z2413,Z3998,(R u32 Z796 32)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4124,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u1 Z102 1),Z1845,Z3616,(R u1 Z102 1)⟩,⟨Z521,Z2135,Z3886,Z521⟩,⟨(R Z908 u50 50),(R Z2487 u108 108),Z4028,(R Z908 u50 50)⟩,⟨(R u21 Z1456 21),(R u57 Z3118 57),(R Z4156 u124 124),(R u21 Z1456 21)⟩⟩,⟨⟨Z178,(R u101 (R Z1904 u69 69) 101),Z3670,Z178⟩,⟨Z594,(R u37 Z2281 37),(R Z3923 u90 90),Z594⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2698 u120 120) u124 124),Z4079,(R (R Z1015 u28 28) u52 52)⟩,⟨Z1520,Z3322,Z1520,Z1520⟩⟩,⟨⟨Z377,(R u37 Z1972 37),Z3764,Z377⟩,⟨Z720,Z2353,Z3949,Z720⟩,⟨(R u85 Z1112 85),(R u56 Z2813 56),(R Z4103 u106 106),(R u85 Z1112 85)⟩,⟨Z1712,Z3439,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1801,Z3570,(R u1 Z39 1)⟩,⟨Z478,Z2048,Z3866,Z478⟩,⟨Z818,Z2425,(R Z4011 u124 124),Z818⟩,⟨(R u57 Z1245 57),(R u57 Z2927 57),(R Z4130 u124 124),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1869 u108 108),Z3620,(R u65 Z118 65)⟩,⟨(R u27 (R u15 Z529 15) 27),(R (R Z2143 u44 44) u58 58),(R Z3901 u90 90),(R u27 (R u15 Z529 15) 27)⟩,⟨(R u27 Z944 27),Z2613,(R Z4036 u90 90),(R u27 Z944 27)⟩,⟨(R u32 Z1501 32),(R (R Z3180 u58 58) u64 64),Z4160,(R u32 Z1501 32)⟩⟩,⟨⟨Z184,(R u37 Z1908 37),Z3716,Z184⟩,⟨(R Z616 u108 108),(R u101 Z2317 101),Z3930,(R Z616 u108 108)⟩,⟨(R u85 Z1061 85),(R u37 (R u21 Z2719 21) 37),Z4083,(R u85 Z1061 85)⟩,⟨(R u32 Z1620 32),Z3331,(R u32 Z1620 32),(R u32 Z1620 32)⟩⟩,⟨⟨Z402,(R u101 Z1996 101),Z3816,Z402⟩,⟨(R u15 Z742 15),Z2385,Z3954,(R u15 Z742 15)⟩,⟨(R u21 Z1133 21),Z2823,Z4108,(R u21 Z1133 21)⟩,⟨(R u114 Z1750 114),Z3491,(R u114 Z1750 114),(R u114 Z1750 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2516497 ok2516497)
