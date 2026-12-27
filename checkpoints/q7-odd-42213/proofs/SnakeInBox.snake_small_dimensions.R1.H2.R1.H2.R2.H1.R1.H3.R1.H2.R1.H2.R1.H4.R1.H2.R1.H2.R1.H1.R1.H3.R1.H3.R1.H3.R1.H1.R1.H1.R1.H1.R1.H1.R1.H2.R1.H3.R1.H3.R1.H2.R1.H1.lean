import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2506472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125356405981236) (lf 57349) (lf 57349)) (lf 11216124826914795126800) (lf 8855446076609906966728) (lf 140203907735759)) (node (node (lf 11342585993) (lf 15772450916) (lf 11342585993) (lf 11342585993)) (lf 4094009373) (lf 51133398294557) (lf 16577781943)) (node (lf 963870385950048390) (lf 8412670172896167502018) (lf 53332690051153) (lf 3293443)) (node (lf 1368103) (lf 6241755205) (lf 136904835916005) (lf 12214992912))) (node (node (node (lf 2483134469) (lf 1925302) (lf 2483134469) (lf 2483134469)) (lf 1482805) (lf 8043744303020015894674) (lf 508966138500743216)) (node (lf 6493974569610265067656) (lf 8523341883) (lf 139103322218715) (lf 17114816699)) (node (lf 2213753419977885646860) (lf 98531217821735768159698950) (lf 106993846205060452603936802) (lf 3244331)) (node (lf 876591) (lf 6376005711) (lf 9150666052579048063144) (lf 125354795368476))) (node (node (node (lf 1105927) (lf 17047249022) (lf 1105927) (lf 1105927)) (lf 100617327796375) (lf 1098999269653250196) (lf 2023669)) (node (lf 14161240211) (lf 4026925088) (lf 9298167940976811344028) (lf 9445872513899808129212)) (node (lf 270365) (lf 57729259987013) (lf 130307497435301) (lf 3195211)) (node (lf 11879686309) (lf 8781650092566125265038) (lf 68727060930605) (lf 14362632278))) (node (node (node (lf 13356032135) (lf 126458199326806) (lf 13356032135) (lf 13356032135)) (lf 12819341499) (lf 6241869907) (lf 16980582645)) (node (lf 14295474325) (lf 55530236715013) (lf 8523604059) (lf 141304359002353)) (node (lf 811043) (lf 745549) (lf 9076843046387410583718) (lf 3228009)) (node (lf 11879702695) (lf 101553901350691461298487312) (lf 9298240007368015970476) (lf 14362673238)))) (node (node (node (node (lf 1204357) (lf 136351522422836) (lf 1204357) (lf 1204357)) (lf 132503030833321) (lf 5839167571) (lf 140203773452463)) (node (node (lf 15944059559941) (lf 15435915366) (lf 15944059559941) (lf 15944059559941)) (lf 68723570810909) (lf 53332555767837) (lf 1153058410315284712)) (node (lf 1319061) (lf 1630279) (lf 53332622835744) (lf 3178773)) (node (lf 127004935774343) (lf 14832771277) (lf 132506789404873) (lf 117657408552976))) (node (node (node (lf 2508919334607006007301) (lf 17047142526) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 32988906012708) (lf 50583239802948) (lf 9445818464107210014896)) (node (lf 7674638256168252850312) (lf 8523341883) (lf 139103053766813) (lf 68727731888189)) (node (lf 121506572181645) (lf 127008023060679) (lf 59930162520101) (lf 3326257)) (node (lf 1532077) (lf 5302181903) (lf 909419) (lf 136349911810076))) (node (node (node (lf 2617434119) (lf 126457259802696) (lf 2617434119) (lf 2617434119)) (lf 1499317) (lf 47834259308566) (lf 2007219)) (node (lf 46732801122323) (lf 680003) (lf 1826911) (lf 69826438225983)) (node (lf 794657) (lf 468418346611163144) (lf 9003056068993060733092) (lf 3342667)) (node (lf 12684992677) (lf 44535523123217) (lf 110016824881924623630434348) (lf 1335403))) (node (node (node (lf 40133315338245) (lf 136353804124246) (lf 40133315338245) (lf 40133315338245)) (lf 12550824091) (lf 14967087323) (lf 16980549845)) (node (lf 117110136348821) (lf 97926681079912863791333380) (lf 8523604047) (lf 141304224751857)) (node (lf 1859747) (lf 1695949) (lf 62129454243941) (lf 3342701)) (node (lf 12819226791) (lf 132506252353743) (lf 62129856897103) (lf 1376363)))) (node (node (node (node (lf 1335431) (lf 1597622) (lf 1335431) (lf 1335431)) (lf 3959857203) (lf 5839151123) (lf 9372026984762365821102)) (node (node (lf 112710479093893) (lf 16108052592) (lf 112710479093893) (lf 112710479093893)) (lf 139100905971869) (lf 68725718556749) (lf 8389615675)) (node (lf 6107144219) (lf 56630687899719) (lf 1153045214564942032) (lf 3195173)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 136905372803301) (lf 10940022812))) (node (node (node (lf 13221568645) (lf 15033983072) (lf 13221568645) (lf 13221568645)) (lf 12685058213) (lf 50583239688212) (lf 9445818463007429755056)) (node (lf 3422740499) (lf 105015844192430) (lf 139103322218701) (lf 68726725247036)) (node (lf 8117414157133615890572) (lf 118211393151111) (lf 59930162274341) (lf 3260741)) (node (lf 1053944579064430754) (lf 14027448519) (lf 1958123) (lf 1376419))) (node (node (node (lf 10134560903) (lf 139651399532616) (lf 10134560903) (lf 10134560903)) (lf 16711590057) (lf 1108007568553951430) (lf 2023603)) (node (lf 46732801122309) (lf 1728707) (lf 53332690001999) (lf 69826371108926)) (node (lf 6509830161) (lf 114912455614601) (lf 61029942616135) (lf 3178845)) (node (lf 15906218125) (lf 62127843418185) (lf 132507057823917) (lf 16912769148))) (node (node (node (lf 11342520455) (lf 126458870415456) (lf 11342520455) (lf 11342520455)) (lf 4094124085) (lf 16846151899) (lf 16443416757)) (node (lf 5838659591) (lf 112713432342661) (lf 123710025162959) (lf 1157564759124410608)) (node (lf 10773132750418740527108) (lf 1794255) (lf 62129454243913) (lf 3342703)) (node (lf 16040583343) (lf 132505178579145) (lf 69826438291535) (lf 16912810108)))) (node (node (node (node (lf 873787397950718084) (lf 15033876576) (lf 873787397950718084) (lf 873787397950718084)) (lf 12550856883) (lf 14295916691) (lf 62129856716849)) (node (node (lf 113809185431687) (lf 138554572243056) (lf 113809185431687) (lf 113809185431687)) (lf 1135011022429913244) (lf 105180088500219139439820828) (lf 17114833147)) (node (lf 102265051635858) (lf 56630151012359) (lf 1153045214564843680) (lf 3227943)) (node (lf 11879653541) (lf 15906480269) (lf 128108474212521) (lf 13087506460))) (node (node (node (lf 11074183301) (lf 16107724912) (lf 11074183301) (lf 11074183301)) (lf 12819292311) (lf 990909030104334484) (lf 811091)) (node (lf 10403111059) (lf 4094042145) (lf 121510330736797) (lf 141304224653501)) (node (lf 4228079639) (lf 8486430125394151096454) (lf 486445941139210276) (lf 3227975)) (node (lf 7315267629) (lf 16040714439) (lf 68727060930661) (lf 1335363))) (node (node (node (lf 11208351879) (lf 136353669906516) (lf 11208351879) (lf 11208351879)) (lf 1531963) (lf 1108007568553853078) (lf 1859795)) (node (lf 14295408787) (lf 55530505183301) (lf 6510338127) (lf 9445881521099733975230)) (node (lf 15100813457) (lf 8560226109437932765320) (lf 495453140528185382) (lf 3211615)) (node (lf 4228243495) (lf 53331750363153) (lf 139104127590605) (lf 1376323))) (node (node (node (lf 110510650499205) (lf 138553498501216) (lf 110510650499205) (lf 110510650499205)) (lf 68723570860061) (lf 53332555817045) (lf 17114783975)) (node (lf 14429642887) (lf 125908377247941) (lf 140202699579599) (lf 3187075)) (node (lf 125905424130181) (lf 1679437) (lf 66527500738633) (lf 3309947)) (node (lf 7583703087) (lf 132506252353737) (lf 110621361574202983892762670) (lf 109963242962996))))) (node (node (node (node (node (lf 155653) (lf 126455917625396) (lf 155653) (lf 155653)) (lf 97318524493969) (lf 8855378520966094717072) (lf 140203907735727)) (node (node (lf 13490069641) (lf 131956697071716) (lf 13490069641) (lf 13490069641)) (lf 8389107757) (lf 68725718605853) (lf 16577650871)) (node (lf 10134659209) (lf 7822338331541218279556) (lf 53332622934096) (lf 3326211)) (node (lf 1324083581831888902) (lf 7315497029) (lf 128108608659657) (lf 13087408144))) (node (node (node (lf 2483200005) (lf 16107618416) (lf 2483200005) (lf 2483200005)) (lf 33538661834773) (lf 1744981) (lf 132507192107217)) (node (lf 7674566190327676371080) (lf 516143) (lf 123709890977949) (lf 16846119099)) (node (lf 88521223397525) (lf 118211393167559) (lf 15504023779) (lf 3309867)) (node (lf 10994736881380318609442) (lf 7449747535) (lf 9150666052579047833768) (lf 126454307012636))) (node (node (node (lf 1543577607) (lf 117661166649416) (lf 1543577607) (lf 1543577607)) (lf 105015642742935) (lf 1761367) (lf 2056437)) (node (lf 7748434236364146507923) (lf 1597507) (lf 9298167940976811278492) (lf 9335178535360133824700)) (node (lf 6509830173) (lf 57729796874311) (lf 9003074085041039229124) (lf 3244363)) (node (lf 12685025453) (lf 1712209) (lf 68726792429645) (lf 15033720928))) (node (node (node (lf 7305658333200028598407) (lf 14362173526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685107379) (lf 8255152219) (lf 16712114405)) (node (lf 14295408773) (lf 55531042086981) (lf 69825364418639) (lf 141304359002337)) (node (lf 1351843) (lf 745551) (lf 9076870068535266164902) (lf 3178861)) (node (lf 12819243183) (lf 123709085573321) (lf 9298226494919463764140) (lf 15033761888)))) (node (node (node (node (lf 1335429) (lf 138550545711156) (lf 1335429) (lf 1335429)) (lf 132503030800529) (lf 6107603027) (lf 131407143362735)) (node (node (lf 86321394720901) (lf 131956831289446) (lf 86321394720901) (lf 86321394720901)) (lf 139100906021045) (lf 68725987057741) (lf 2056315)) (node (lf 1319049) (lf 47834058006599) (lf 53332488618016) (lf 3326229)) (node (lf 127005875364007) (lf 15906513101) (lf 132506789404841) (lf 126453501706256))) (node (node (node (lf 9463472261) (lf 13423370312) (lf 9463472261) (lf 9463472261)) (lf 32988906012692) (lf 50583239802900) (lf 8892402629997261095088)) (node (lf 7674638256168252833928) (lf 8523341871) (lf 123709890928845) (lf 68727664902236)) (node (lf 6936696433977169445004) (lf 118210990497927) (lf 59930430971973) (lf 3350935)) (node (lf 1925293) (lf 7449862223) (lf 876643) (lf 138548935098396))) (node (node (node (lf 4764917767) (lf 13422649416) (lf 4764917767) (lf 4764917767)) (lf 1499305) (lf 51682885550102) (lf 2056439)) (node (lf 29139004465157) (lf 811075) (lf 53332690034775) (lf 69827176546398)) (node (lf 2214830097) (lf 468418346611146760) (lf 9003074083391570215076) (lf 3178833)) (node (lf 11611185293) (lf 62128917192783) (lf 110016824868412175078228012) (lf 1925283))) (node (node (node (lf 1188959098322862084) (lf 138552827412566) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16845856923) (lf 16846135515) (lf 16980549813)) (node (lf 117110136283269) (lf 97926681115943859833552900) (lf 105785658228184424664186958) (lf 141304224751841)) (node (lf 1351717) (lf 1679555) (lf 66527500755045) (lf 3211631)) (node (lf 11745419407) (lf 123709085573265) (lf 62129856897071) (lf 1925288)))) (node (node (node (node (lf 1597575) (lf 13423263816) (lf 1597575) (lf 1597575)) (lf 3557187603) (lf 102157552558725185994768402) (lf 1974385)) (node (node (lf 918828891648401540) (lf 16912449643) (lf 918828891648401540) (lf 918828891648401540)) (lf 139100905906333) (lf 51132995575837) (lf 8523833435)) (node (lf 10404369013426366930962) (lf 47833655336967) (lf 1013431976714698912) (lf 3227941)) (node (lf 8486322024707295297670) (lf 13758931085) (lf 132506789388489) (lf 11275567132))) (node (node (node (lf 10000375941) (lf 15302418532) (lf 10000375941) (lf 10000375941)) (lf 103915996881045) (lf 121510330785941) (lf 1007715)) (node (lf 10134659219) (lf 139650796044470) (lf 123709890863261) (lf 139105067180221)) (node (lf 6375612443) (lf 127007486173319) (lf 486445941139456068) (lf 3293509)) (node (lf 1417261) (lf 14966989007) (lf 1925347) (lf 12080930868))) (node (node (node (lf 11208302727) (lf 126458065109076) (lf 11208302727) (lf 11208302727)) (lf 2039989) (lf 999917328870719638) (lf 2056419)) (node (lf 10182836931262867980292) (lf 1859779) (lf 69825498701911) (lf 141304358756543)) (node (lf 10805813393) (lf 114912455598217) (lf 495453140528414790) (lf 3195229)) (node (lf 3288719399) (lf 44535388905489) (lf 139104396091597) (lf 17046986878))) (node (node (node (lf 13490004103) (lf 15772418144) (lf 13490004103) (lf 13490004103)) (lf 4094124061) (lf 14698569883) (lf 17114800375)) (node (lf 12282159251) (lf 125908377215173) (lf 140202833862871) (lf 1157564758855909600)) (node (lf 10773348923200854310916) (lf 1925327) (lf 66527500755017) (lf 3252619)) (node (lf 16040452239) (lf 114912724066449) (lf 69826438291503) (lf 17047027838)))) (node (node (node (node (lf 1409359877) (lf 15302312036) (lf 1409359877) (lf 1409359877)) (lf 12282388627) (lf 14698602707) (lf 508967238281003088)) (node (node (lf 113261375774854) (lf 139654083887216) (lf 113261375774854) (lf 113261375774854)) (lf 1135011022027194524) (lf 105181121531399715726917660) (lf 16980599003)) (node (lf 119859250954395) (lf 56630687883271) (lf 1153045214430625952) (lf 3309863)) (node (lf 11342749833) (lf 8707854109071898083468) (lf 136905372803273) (lf 109961632350236))) (node (node (node (lf 13221666949) (lf 16644595832) (lf 13221666949) (lf 13221666949)) (lf 12282290327) (lf 1098999269653364884) (lf 811059)) (node (lf 12013723795) (lf 4161241136) (lf 139103053717661) (lf 9445872513900345131228)) (node (lf 6375858199) (lf 8486466157489704943750) (lf 130307766132963) (lf 3293511)) (node (lf 4094009381) (lf 16040845519) (lf 62129722662989) (lf 1597603))) (node (node (node (lf 13355835527) (lf 139652204838996) (lf 13355835527) (lf 13355835527)) (lf 4228358203) (lf 9076798001593970114710) (lf 1859763)) (node (lf 117108525670547) (lf 42336097181701) (lf 8523620447) (lf 9445881521099197104318)) (node (lf 123156108116112) (lf 1044945627757707400) (lf 9076870068535266394310) (lf 3318163)) (node (lf 3154436111) (lf 62127843385361) (lf 139104127590573) (lf 1597608))) (node (node (node (lf 11342520453) (lf 139653010145376) (lf 11342520453) (lf 11342520453)) (lf 4094074925) (lf 68725987057755) (lf 17114783959)) (node (lf 14429905047) (lf 117111747289221) (lf 1008928926708973774) (lf 3195139)) (node (lf 125906229502117) (lf 5436448837) (lf 66528037642313) (lf 85771570872336)) (node (lf 3288702993) (lf 123709085524113) (lf 140203907735783) (lf 116560312827956))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080472116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132503030849705) (lf 8855446076609906966672) (lf 132507191861423)) (node (node (lf 110512261177481) (lf 138553766936676) (lf 110512261177481) (lf 110512261177481)) (lf 8389107741) (lf 53332555767885) (lf 2039929)) (node (lf 1319063) (lf 8412634141899923931268) (lf 53332622934048) (lf 3350935)) (node (lf 127005338443943) (lf 7315628109) (lf 128108608659625) (lf 109960827043856))) (node (node (node (lf 4630683653) (lf 16644489336) (lf 4630683653) (lf 4630683653)) (lf 29140480991253) (lf 51132995624981) (lf 141303419363537)) (node (lf 7674638247921714299016) (lf 8523341871) (lf 139103053766869) (lf 2072701)) (node (lf 103914654638235) (lf 127007486189767) (lf 8634112179769926238370) (lf 3326251)) (node (lf 1433773) (lf 6375989319) (lf 9150666052578913616040) (lf 10469859356))) (node (node (node (lf 2617319431) (lf 123158724870216) (lf 2617319431) (lf 2617319431)) (lf 9076653868811560468630) (lf 51682885648454) (lf 2007267)) (node (lf 1220629) (lf 565315) (lf 9298154428528259072156) (lf 9445872510601273245884)) (node (lf 270353) (lf 468418346611163204) (lf 9003074085041039229092) (lf 3260747)) (node (lf 11879686285) (lf 53331750412361) (lf 68726792429613) (lf 15302156388))) (node (node (node (lf 1122313) (lf 15772336214) (lf 1122313) (lf 1122313)) (lf 12685107355) (lf 8255168603) (lf 16712114389)) (node (lf 14295670933) (lf 55531042021381) (lf 6376054863) (lf 141304358969569)) (node (lf 1368227) (lf 876635) (lf 9076870067985174806694) (lf 3244397)) (node (lf 11879702671) (lf 132505178595529) (lf 1957999) (lf 15302197348)))) (node (node (node (node (lf 1597573) (lf 139650057355316) (lf 1597573) (lf 1597573)) (lf 1080961229026328744) (lf 5704933395) (lf 140203773255855)) (node (node (lf 95118293082253) (lf 138553901154406) (lf 95118293082253) (lf 95118293082253)) (lf 139100906021021) (lf 53332555702301) (lf 8523849851)) (node (lf 87970997764232) (lf 56630151028807) (lf 141302345490593) (lf 3326235)) (node (lf 127005338427527) (lf 14027432077) (lf 136904835915977) (lf 9664552976))) (node (node (node (lf 10000343173) (lf 14228676692) (lf 10000343173) (lf 10000343173)) (lf 29140413874196) (lf 46734747664404) (lf 9445818464107209818288)) (node (lf 1543675923) (lf 140200551866551) (lf 139103322218709) (lf 68727664902204)) (node (lf 8117288054694580748428) (lf 127007083520135) (lf 59930430971941) (lf 3178821)) (node (lf 1532079) (lf 7449731087) (lf 1007723) (lf 139648446742556))) (node (node (node (lf 4765048839) (lf 131954818023496) (lf 4765048839) (lf 4765048839)) (lf 2039991) (lf 118211661586583) (lf 2023651)) (node (lf 46731190509573) (lf 1614019) (lf 69825498701915) (lf 69827176546366)) (node (lf 53328528777233) (lf 114912455614661) (lf 9003074085041038983332) (lf 3342673)) (node (lf 15906218149) (lf 53331750412305) (lf 139104396091621) (lf 16107462768))) (node (node (node (lf 1188989884648439812) (lf 139652339056726) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 9224227824150620029082) (lf 14832853147) (lf 16443547861)) (node (lf 1237015) (lf 117111747322053) (lf 123710025195735) (lf 141304224686305)) (node (lf 55528894341157) (lf 1794253) (lf 57731273498697) (lf 3285391)) (node (lf 16040452263) (lf 132505178595473) (lf 69826572574799) (lf 16107503728)))) (node (node (node (node (lf 1335443) (lf 14228570196) (lf 1335443) (lf 1335443)) (lf 12282405043) (lf 14430150867) (lf 62129856946257)) (node (node (lf 918828892453707908) (lf 17046683755) (lf 918828892453707908) (lf 918828892453707908)) (lf 851282596235411612) (lf 68725718556701) (lf 8523833403)) (node (lf 120407060603027) (lf 56629748359175) (lf 1153045214564941984) (lf 3326245)) (node (lf 97318121824421) (lf 15906611405) (lf 132506789388457) (lf 98966515908636))) (node (node (node (lf 11074117765) (lf 15436636262) (lf 11074117765) (lf 11074117765)) (lf 9002857884217955877012) (lf 121510330671253) (lf 1007699)) (node (lf 10403094675) (lf 139650796011694) (lf 139103322218653) (lf 141304224719037)) (node (lf 4228128791) (lf 127008023044231) (lf 486445941139456036) (lf 3342661)) (node (lf 3288703013) (lf 16040730831) (lf 2056427) (lf 1490979))) (node (node (node (lf 13355786375) (lf 15772319828) (lf 13355786375) (lf 13355786375)) (lf 2039977) (lf 1108007568553951382) (lf 2056403)) (node (lf 10182981046450943836164) (lf 1613893) (lf 6510338135) (lf 9445881521099734106334)) (node (lf 15100813469) (lf 1044949476249747652) (lf 495453140528414758) (lf 3277149)) (node (lf 4228259887) (lf 62128917192781) (lf 139104396091565) (lf 12080971828))) (node (node (node (lf 9731907717) (lf 131956428636256) (lf 9731907717) (lf 9731907717)) (lf 8389107771) (lf 9224371956933029675162) (lf 16712130791)) (node (lf 14429642899) (lf 117111478853765) (lf 140202833862863) (lf 1157563659344281824)) (node (lf 125905692598437) (lf 1794243) (lf 66528037642341) (lf 3187075)) (node (lf 1450033) (lf 132506252353741) (lf 110620845065368920025317422) (lf 12215287860)))) (node (node (node (node (lf 2483101701) (lf 15436529766) (lf 2483101701) (lf 2483101701)) (lf 12550824083) (lf 14430134419) (lf 508967238281003056)) (node (node (lf 2951623176328392572936) (lf 138555109113976) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1564735) (lf 105181121517887267174711324) (lf 16980598971)) (node (lf 119859250946194) (lf 98530627489893313900199942) (lf 1859683) (lf 3162411)) (node (lf 8560081976655523119240) (lf 1695823) (lf 132506789159081) (lf 116558702215196))) (node (node (node (lf 13221798021) (lf 16913031292) (lf 13221798021) (lf 13221798021)) (lf 16577388711) (lf 1098995421161226388) (lf 679987)) (node (lf 14161207443) (lf 4161241120) (lf 139103053652125) (lf 9445872513900345131196)) (node (lf 423372451980984334) (lf 1646665) (lf 130307497681093) (lf 3342663)) (node (lf 7315234853) (lf 14966972559) (lf 62129722662957) (lf 13423108168))) (node (node (node (lf 11208417415) (lf 123159664394326) (lf 11208417415) (lf 11208417415)) (lf 8254890043) (lf 1794139) (lf 1728691)) (node (lf 117110136283283) (lf 55531042054213) (lf 69825364451415) (lf 9445881518900173848766)) (node (lf 303139) (lf 1044949476249747592) (lf 9076870068535266394278) (lf 3309923)) (node (lf 7449468967) (lf 62128917192721) (lf 130307497500845) (lf 13423149128))) (node (node (node (lf 13490004101) (lf 126459138850916) (lf 13490004101) (lf 13490004101)) (lf 4094074909) (lf 53332555816989) (lf 17114783927)) (node (lf 118209782145171) (lf 125907840311429) (lf 1144036915530088654) (lf 3227907)) (node (lf 125905692565637) (lf 6241787981) (lf 13282160193960349040712) (lf 10939924496)) (node (lf 7583703085) (lf 132505178546321) (lf 132507192058063) (lf 117659824472116))))) (node (node (node (node (node (lf 1106053) (lf 131953475846196) (lf 1106053) (lf 1106053)) (lf 97318390276241) (lf 1728595) (lf 140203773452495)) (node (node (lf 13490266249) (lf 139653278580836) (lf 13490266249) (lf 13490266249)) (lf 68723570810925) (lf 68725987057749) (lf 17249018089)) (node (lf 1237129) (lf 8412670172895966150788) (lf 436900847076114464) (lf 3211529)) (node (lf 127005875314855) (lf 14027432133) (lf 136905372803303) (lf 116557896908816))) (node (node (node (lf 4630814725) (lf 16912924796) (lf 4630814725) (lf 4630814725)) (lf 33538661720085) (lf 51132995510293) (lf 9445818464107210014928)) (node (lf 7674638256168252850316) (lf 1040447) (lf 121510733455517) (lf 68727732019293)) (node (lf 103914654638229) (lf 113812943986823) (lf 1876069) (lf 3178801)) (node (lf 1417379) (lf 7449731143) (lf 893035) (lf 131951865233436))) (node (node (node (lf 4764803079) (lf 125357748158536) (lf 4764803079) (lf 4764803079)) (lf 12282405033) (lf 51682885648406) (lf 2007251)) (node (lf 46731190509587) (lf 581699) (lf 9298167940976408625308) (lf 2089087)) (node (lf 6509830161) (lf 468414498119122952) (lf 8707908163813707907236) (lf 3293515)) (node (lf 15906250925) (lf 62127843434569) (lf 110016382146554406048989228) (lf 15436374118))) (node (node (node (lf 40133315338247) (lf 131955757547606) (lf 40133315338247) (lf 40133315338247)) (lf 16845873339) (lf 4501428942933745877018) (lf 16980549861)) (node (lf 117108525670533) (lf 97926090784102505085681668) (lf 8523604055) (lf 141304358904033)) (node (lf 1466531) (lf 12175328519692063703106) (lf 1908841) (lf 3309933)) (node (lf 16040468655) (lf 114912858284177) (lf 69826572574823) (lf 15436415078)))) (node (node (node (node (lf 1204359) (lf 1491011) (lf 1204359) (lf 1204359)) (lf 1466419) (lf 6107619411) (lf 8855513644349823500462)) (node (node (lf 112710479126669) (lf 139653412798566) (lf 112710479126669) (lf 112710479126669)) (lf 139100905971885) (lf 68725987057693) (lf 8389615707)) (node (lf 3959660571) (lf 43435608825863) (lf 141302345474257) (lf 3178789)) (node (lf 127005875298439) (lf 14832738501) (lf 128108608430249) (lf 138548129792016))) (node (node (node (lf 11074084997) (lf 14362894422) (lf 11074084997) (lf 11074084997)) (lf 32988905898004) (lf 414377900465750036) (lf 9445818464106941382832)) (node (lf 5570207763) (lf 140200551833775) (lf 123709890928797) (lf 68727664771132)) (node (lf 8117414155484147122316) (lf 127008023109831) (lf 57731139018789) (lf 3227973)) (node (lf 1532067) (lf 4058707078566841466894) (lf 1941739) (lf 1376291))) (node (node (node (lf 9597689991) (lf 138551887888456) (lf 9597689991) (lf 9597689991)) (lf 1482921) (lf 122609976533143) (lf 2023635)) (node (lf 46732801187861) (lf 1630403) (lf 6510338139) (lf 69827176415294)) (node (lf 6509830173) (lf 128107132035271) (lf 1892455) (lf 3162451)) (node (lf 15906349229) (lf 53331750395977) (lf 132507057823949) (lf 16644333688))) (node (node (node (lf 9731907719) (lf 125359358771296) (lf 9731907719) (lf 9731907719)) (lf 1548349) (lf 14967070931) (lf 16443547829)) (node (lf 5838659603) (lf 125907840344261) (lf 140202833862875) (lf 141303956250849)) (node (lf 55528894275589) (lf 1695939) (lf 66528037642343) (lf 3309935)) (node (lf 12819226767) (lf 123709085556937) (lf 69826572574767) (lf 16644374648)))) (node (node (node (node (lf 1597587) (lf 14362787926) (lf 1597587) (lf 1597587)) (lf 12148170899) (lf 14698586323) (lf 62129856946225)) (node (node (lf 5301739535) (lf 17047576702) (lf 5301739535) (lf 5301739535)) (lf 1135011022429913260) (lf 68725718491165) (lf 114248139091603012690067514)) (node (lf 120409073885339) (lf 56630687948871) (lf 9445746397716005126304) (lf 3211559)) (node (lf 11879653543) (lf 14832738445) (lf 136904835899593) (lf 12215091228))) (node (node (node (lf 13221601413) (lf 1597547) (lf 13221601413) (lf 13221601413)) (lf 12819292327) (lf 1098999269653364932) (lf 1007667)) (node (lf 12013707411) (lf 4228358193) (lf 139103053717709) (lf 141304224653533)) (node (lf 6375612439) (lf 7896134315035445444742) (lf 468429893160960036) (lf 3211591)) (node (lf 4094042157) (lf 14966972615) (lf 1941613) (lf 1491107))) (node (node (node (lf 10134610055) (lf 131955623329876) (lf 10134610055) (lf 10134610055)) (lf 136351657132200) (lf 1108003719927611542) (lf 2056371)) (node (lf 10537312403) (lf 46734412161093) (lf 69825498701903) (lf 9445881521099734106302)) (node (lf 123705863938193) (lf 936859236700815496) (lf 468430992672604198) (lf 3293533)) (node (lf 7449485359) (lf 62128917192777) (lf 132507057627309) (lf 1491112))) (node (node (node (lf 92918464454789) (lf 136354475212896) (lf 92918464454789) (lf 92918464454789)) (lf 68723570860085) (lf 1810525) (lf 16712130775)) (node (lf 12282159239) (lf 125907571875973) (lf 140202699612375) (lf 3162371)) (node (lf 125906229469349) (lf 1053962173398220994) (lf 62129454227529) (lf 3219847)) (node (lf 3288719377) (lf 123709085556881) (lf 110621361578709332567638062) (lf 13087703092)))) (node (node (node (node (lf 4630585349) (lf 1491051) (lf 4630585349) (lf 4630585349)) (lf 6863008549520194945170) (lf 14698569875) (lf 508967238012370992)) (node (node (lf 2951695242168969052168) (lf 139654889193596) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 516155) (lf 123709890978005) (lf 17114816731)) (node (lf 1286173) (lf 98531217785703672605851654) (lf 6913040483) (lf 3195179)) (node (lf 385069) (lf 5436465223) (lf 136904835670185) (lf 117658213859356))) (node (node (node (lf 7231862348606289805445) (lf 17046683715) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16577388695) (lf 9003002017000365523092) (lf 67076786634802)) (node (lf 12013756563) (lf 4161142816) (lf 8265136760400524181660) (lf 9445872513900345000124)) (node (lf 1318945) (lf 44535120453701) (lf 130307766132933) (lf 3162443)) (node (lf 7315365933) (lf 16040714383) (lf 68727060930637) (lf 14228414548))) (node (node (node (lf 13355901063) (lf 125358687682646) (lf 13355901063) (lf 13355901063)) (lf 4501284810151336230938) (lf 6376104027) (lf 9224480056518695862450)) (node (lf 10537312389) (lf 46734143692805) (lf 6376087639) (lf 9408965512754617893054)) (node (lf 319523) (lf 1044949476249731208) (lf 8781695141208057757862) (lf 3342691)) (node (lf 7449600047) (lf 101553901283135817486237712) (lf 8855504637150434525356) (lf 14228455508))) (node (node (node (lf 110512261111941) (lf 15301697636) (lf 110512261111941) (lf 110512261111941)) (lf 8389107765) (lf 68725718605909) (lf 16577781975)) (node (lf 118209782145159) (lf 125908377182341) (lf 1843297) (lf 3252619)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 132506789404901) (lf 11275468816)) (node (lf 7583703057) (lf 132506252353681) (lf 132507192058031) (lf 123157382692916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x111234bc5ad0d2d 0x15bc41148a18622 0x1a3436748a3903a 0x229e2048446914b) (w 0x22a635586350851 0x24a455c6350d9d 0x190c36040938726 0x13e422846c18d8a)) (q (w 0x7b412246c58cf6 0xa4c0d882af0dae 0x1532456c6c1051a 0x5ca2a3c5470c8a) (w 0x1437b86f90e1e 0x194432d855c8a9b 0x22be2f386cc8ca3 0x22c632786550da9))) (q (q (w 0x10ec2e6803b0609 0x19a434d86bb086e 0x2d408c48b3882e 0x99408e41238246) (w 0x111a08ec12d0262 0x191c21c48b58c7a 0x195421d44398882 0x22de33486bb0883)) (q (w 0x22e633486990d75 0x115245dc4090855 0x1a3435748bd8cf6 0x23062738446917f) (w 0x114e229864f08b1 0x10f222cc4f10646 0x8dc0c948c385ea 0x173440048c583d2)))) (q (q (q (w 0x1aea463c8071016 0x147c2a948c98c96 0x2336072843a9197 0x1fc43f285cd1171) (w 0x233e3ef87ed0fe6 0x1afa468c7770e81 0x199434448d38d32 0x93c12987ee91ab)) (q (w 0x235e2b7861e84a7 0x111246cc32b00c5 0x18e429b48db8c72 0x237e2cc854291bb) (w 0x115a470c3290ac1 0x1a3436548e38652 0x239e31a86ca91cb 0xbb421b48e9888a))) (q (q (w 0x23b6204842c91d7 0x2022477c68d0d99 0x94e12987d504aa 0x2332404c6990d79) (w 0xcac22948cd8ce2 0x234a479c4f311e3 0xbb421c48f58dc6 0x23e61fc851a91ef)) (q (w 0x1f5247dc29d057d 0x1b0247ec7df01ca 0x19a43fd48ff8b9a 0x1d6c3a349018cd6) (w 0x240e0d183670e46 0xeb61d483ad11d1 0x1afa474c32b0031 0x1c14392490584de))))) (q (q (q (q (w 0x18ec29b47258346 0xa4433586be920f 0x242e2f386d09213 0x1f54486c24b0fe9) (w 0x244612487d6921f 0x243e4878913849e 0x24563c9824b0f2d 0x245e1ad838706b9)) (q (w 0x1f3e3e7883b0031 0x20ee3f4824b103d 0x209612582551049 0x1b0248cc24d0fad) (w 0x247625e891b8ba6 0xbb425c80db0871 0x248615681b0923f 0x23c2474c2cf11d1))) (q (q (w 0x55408648f189da 0x249634986ce9247 0x1442493c69b08e9 0x18f421649298962) (w 0x1c8e39181a29257 0x24b63f1825510ed 0xedc234838f06ed 0x1aea497c5190a36)) (q (w 0x11d2456c8ad0c92 0x111a08ac41f022a 0x9f411549319156 0x123c14486ae9267) (w 0x24de25c88f6926b 0x22fa49cc0830219 0x7fc160493b84fe 0x24fe1798548927b)))) (q (q (q (w 0x8aa4a0c6a30cbd 0xf5c28449438c7a 0x251e13f86ae928b 0x17d41b388d10ed5) (w 0x252615382be91a3 0x1bf24a5c6990da9 0x14390894d8ee6 0x15240e685e0929f)) (q (w 0xa3c0d849518a86 0x25343a1428b8516 0x1d0a4a6c367000a 0x18cc29a49538ee6) (w 0x255e269844492ab 0x142a4acc2dd0851 0x17642a1495b82a2 0x257e2ec854492bb))) (q (q (w 0x258614682930361 0x1c0a4b1c1eb0135 0x18e429947038e0a 0x197a4b2c4290e0b) (w 0x106c35189678432 0x25a634686aa8d47 0x10aa4b5c69b0cbd 0x25be244896d819e)) (q (w 0x25c640d85b91045 0xdda4b9c27f0455 0x18bc31483b10bae 0x71c3134975859e) (w 0x189c2f189778c5e 0x7840cb819092f3 0x25f635081b092f7 0xb024bfc27f0581)))))) (q (q (q (q (q (w 0xf74284498183ea 0x26161e1850a9307 0x261e3468487128d 0x1bf637f86fd0009) (w 0x1dc237fc5b90d55 0xb7440949898e4a 0xe0c355498b9036 0x263e0c281b0931b)) (q (w 0x8aa4a7c94f0345 0x87432f49918c6e 0x1c8639081a29327 0x14ca4cac29d0dbd) (w 0x1d0c1b349978c66 0x266631a86ae8e87 0x15dc1a2499b8852 0x6a4158499d85ba))) (q (q (w 0x2fe05f821e933f 0x1b3a10fc5db0a89 0x121421449a18c6e 0x1be437b80049347) (w 0x1be624485048def 0x1bfa4d2c0ed0895 0x16d44be49a78d1a 0x25f634c86d68b6b)) (q (w 0x11224bdc16512f5 0x12243cb49a98812 0x17d415089889357 0x262636586cf03be) (w 0x208a4d6c9450fb9 0xbfc2a449af928a 0x8ac31b86ae9363 0x26d617f84389367)))) (q (q (q (w 0x26de3f084d30fe5 0x10ea129c68504a5 0x10244b749b98976 0x26f620a84549377) (w 0x26fe13582690cbd 0x27062e082870d59 0x1b7a14bc265052d 0x6b43508191055a)) (q (w 0x9543eb42ad82ca 0x6a414d424d849a 0x9fc35642998532 0x15241c885448537) (w 0x24b6342892c9387 0x271627382a70d9d 0x14d24e3c4950d5d 0x125445d49c98c76))) (q (q (w 0x18bc1c586289397 0x112431c8552939b 0x27462f386ca939f 0x240a4e9c4950855) (w 0x1682087c10f0222 0x4461ab835b07f2 0x11424eac6090361 0x13b422849d789e2)) (q (w 0x107422b49d98836 0x277634180fd13b7 0x271a4efc51f0aa9 0xee430849c78d1a) (w 0x278e0e5813093c3 0x17c62f885f31205 0x14424f2c6390aad 0x148c2ae49e788ee))))) (q (q (q (q (w 0x27ae319855293d3 0x27b625883ef0a35 0x27be1f484f10a31 0x10e24f8c5b90d59) (w 0xc242b049f388ee 0x27de188844a93eb 0x6424fcc5e50ab5 0x90e0f4824300ba)) (q (w 0x15824fdc5cd0d79 0x39421e49fd80aa 0x28062b285a293ff 0x19e42b286530dad) (w 0x281633c85609407 0x12503c3db0695 0x19e42ae47038e06 0x282e27684529413))) (q (q (w 0x152a506c4f308a5 0xabc49041c7838e 0x283e196835c9243 0x187245ec4f31179) (w 0x179436f4a118bce 0xf6c3104a13853a 0x285e01a8130942b 0x2866188851f0aad)) (q (w 0xd7250dc68d1389 0x10ea50ec3f90b12 0xc244fc4a1f895a 0x274e06789d293f3) (w 0x2872510c5230ab5 0xa143cb4a1d865a 0x180c2da4a23904e 0x1b62512c6dd0db2)))) (q (q (q (w 0x254c3974a27853a 0x152a4a9c2e906ce 0x1b72514c6bb0ca6 0x221236dc6db0c96) (w 0x24a36ec84f05ba 0x1644b14093806e 0x90e0b2824280b3 0x183a19dc2cf0675)) (q (w 0xb3c19c460f8b62 0x149616985248673 0xc0219bc2cf066d 0xb442104301859a) (w 0xc1e16683068843 0xc12181c2cd0605 0x5940c84305859a 0x64e0b281928323))) (q (q (w 0x177a308c5b10c21 0x16bc2f045df8b5e 0x178e2d785e28bc3 0x23120bfc16302fd) (w 0x9a405f48c582ca 0x9a62d889e0817f 0x17222e5c5a70b95 0x169c2e345c98b4e)) (q (w 0x57e0af81828b8f 0xbaa0c1c2c90825 0xb1417442eb858a 0xc76163831c85d3) (w 0xc7a190c2c70641 0x5740b8431f858e 0x104e2d485f682e3 0x17e2173c2c505cd))))))) (q (q (q (q (q (q (w 0x16a42fa45f78b52 0x14862d585208beb 0x257a0b9c15d02e5 0x19b449f45f98cce) (w 0x87e333821e927f 0x27fa4afc66d1361 0x15b450c49638ce2 0x27863338a289363)) (q (w 0x25d2497c2cd125d 0xdd445941ab8356 0xeb627183ac9167 0x22b22f8c5a90be1) (w 0x5742a648ad8d32 0x1536380800482bb 0x68a002c6fb0009 0x1c7c0d146fb8e3a))) (q (q (w 0x1c0639f83668347 0xd9a38ec74106cd 0x1d1c1b3471f8e8a 0xd9e3a483668e7f) (w 0x14820c1c74f0305 0x1d7429047418ebe 0x1a5e3bc86968a43 0x1c0237dc7750df5)) (q (w 0x1dd40c147018eea 0x1c463bb87108307 0x123a2c7770ea5 0x1ddc0d140058eee) (w 0x1c763bb871c8347 0x1c62389c7730e25 0x1dcc39747198ee6 0x1ce63b987388e5f)))) (q (q (q (w 0x1cc23a3c7730ec1 0x1db438f47318eda 0x1cce3ad87328e3f 0x1d5a39dc75b0e75) (w 0x1d6c2a647498eb6 0x1cfe3ad873e8a9b 0x1c3238ac72b0e29 0x1cac385470d8e56)) (q (w 0x1ca639587288e17 0x621b7c36f0031 0xb3400c42d185a2 0x1cae41b8018859b) (w 0x62161c2c30031 0xb4c00c42cf859e 0xdae1b5801885a7 0x621bac3750031))) (q (q (w 0x20cc00c474f8fb6 0x1d5e41580188ea7 0x623adc82d0031 0x210400c475d907a) (w 0x1d8641c80188ebf 0x623b6c82f0031 0x20d400c47739022 0x1dde41880188eeb)) (q (w 0x623bcc7f70031 0x1e6400c47838f06 0x5e00b83768033 0xdda3ccc7bb06ed) (w 0x4c1bb400d801a 0xdde3e587988027 0x2fa292c1690a49 0x1f2439540bf82ce))))) (q (q (q (q (w 0xb0e3dc82c28e57 0x1d02169c16905a5 0x584290474182c2 0x14863d8874e82c3) (w 0x1d5a3a7c7c50ea5 0x1efc3ad47538f7a 0x1d6e3e8875c8eaf 0x1d823aec7d30ebd)) (q (w 0x1f043b6475f8f9a 0x1db63db87728ec3 0x1dda3b9c7c70ee9 0x1ecc3bc47758f86) (w 0x1de63be87828eef 0x22ca00cc7910031 0x19f4456477d86da 0x1e4631d822c8f07))) (q (q (w 0x1e66009800d05a1 0x1ee620c88b10c02 0x1e623ddc9070451 0x16bc2e987b909ea) (w 0x10ec45b8419082e 0x28722d7c669095a 0x9fc3d5479980e6 0x8444a747b984fa)) (q (w 0xbdc1af47bd8426 0xb323e1c59307f2 0xb023e5c0f701e6 0x1a042b047d184fa) (w 0x82414a47db830e 0x1b0435d86310d3a 0x1fde2ca86670b9a 0x20462e783f50c4d)))) (q (q (q (w 0x20ae27784f50025 0x177c416c1cf0d7d 0x10e41c88655105f 0x12b445b86690876) (w 0x20ce15382bc9063 0x148241ac0cf0859 0xd7241bc0d901c6 0x20f61fc88398b3a)) (q (w 0x18a2420c27d1065 0xac2456c58b0bf6 0x1a644a586d903e2 0x104418986fc9167) (w 0x1cfa208c4470896 0x20a245bc4e509be 0x7fc15f494f854e 0x1f2c167835a92eb))) (q (q (w 0x208a4ffc0f301ee 0x221a50cc81b0aea 0x211a50ec8510af2 0x204a514c5750af6) (w 0x222a515c81b0af2 0x1aea516c56b0aea 0xfa4288482f905e 0x20ba518c4f5145f)) (q (w 0x22e434c84370722 0x213a519c4ad0cd2 0x148251ac8850af2 0x2852079c0f701e6) (w 0x61c2ae4a158af6 0x16542918a378bf6 0x18cc3554a398cfa 0x102c4a64a3b8a6a)))))) (q (q (q (q (q (w 0xf5c1a5494d881a 0x28fe495822a947b 0x2492520c6990db1 0xf541b34a43899a) (w 0x195422b4a458796 0x29262678504948f 0x292e39f87670b95 0x1412526c4790851)) (q (w 0x19ec52044cd899a 0x294623c8a48949f 0x1afa529c3950bbd 0x11f42664a558d3a) (w 0x295e26486ce899b 0x1b1252cc32706ad 0x12dc4754a5b8646 0x147c2f3855294bb))) (q (q (w 0x34009875c94bf 0x1e40554a61912e 0xf542854a638116 0x16b4356889294cb) (w 0x1a344f84a678b4e 0x16e42438a3a94d3 0x29ae062843a9477 0x29b61c980370609)) (q (w 0x1aba537c5ad0d55 0x9e613c8a718d22 0x1b32539c67b0dbd 0x10a253ac1d503ae) (w 0x1b4253bc2c9058a 0x172253cc1d503ae 0x29ee2d387010ec6 0xf7e1ef87010e95)))) (q (q (q (w 0x1d2e33f832908a1 0x1cd253ec1b90b91 0xb1401282e70e06 0x2a06370894a94ff) (w 0x29ba541c5ab0a69 0x6dc3584a6f8b4e 0x29c613a8a70950b 0x277a543c04b0aad)) (q (w 0x14d2544c1d703a6 0xb8c4a64a8b8a3e 0x2a3653b842b0862 0x2a3e1d283ab0aa5) (w 0xb9a543c049150d 0x17ec31742e786f6 0x2a4e28f85329523 0x2a561c083850a71))) (q (q (w 0x109423080af0305 0x29f439287688307 0x16a43654a7d8b4e 0x1a543674a978b5a) (w 0xe142994a998542 0x2a76194855a9537 0xaf254fc5fb0b12 0x2a8635f829d04de)) (q (w 0x135c28483a30d95 0x2a0e2d38a829547 0x2a962e281b70d59 0x2a9e35385290c7d) (w 0xb32554c9970d59 0xa7c15e4aab807a 0x25545524aad84ea 0x4c3a74aa58b8a))))) (q (q (q (q (w 0x2a12557c00d002e 0x17ec37a4a858372 0x238a558c6d90dbe 0x17ec2b14ab3882a) (w 0x63c1224ab58cf6 0x2aae0b18aaa956f 0x2ae61bd837f12c9 0xafa55dc68b0dbd)) (q (w 0x16ac2994abd8546 0x1a543664abf8b4e 0x2b0e300894a9583 0x19ac14785d51011) (w 0x234e37088d2958b 0x6041224ac78cd6 0x2b2e00b82ce9593 0x2b361bd837f1151))) (q (q (w 0x2b3e39f87670b8d 0x2b462c485fb0ab9 0x2b4e2ff818b0ab9 0x1d82562c6e11589) (w 0x219400b800d0026 0x116c32c855a8ec3 0x21962c483290bf6 0x156c12186530dbd)) (q (w 0x19fc2fd8ab510ca 0x3fc22b48658652 0x10a255ac6830656 0x16244324ad58816) (w 0x1d2e20a874a90cb 0x158a56bc32906b9 0x4c5554ad98bfe 0x29362058a4c95b7)))) (q (q (q (w 0x225e44b801714c1 0x1412530c4870a09 0x121c4134add891e 0x121c2dc896495bf) (w 0x3a4075801895c3 0xc8c1958aca81d7 0x5c009875e9597 0xa0c1604ae39122)) (q (w 0x245c183835a95cb 0x3ae06e80ea95cf 0x15842ad81ed0321 0x14962d9852495d3) (w 0x16ce1ae803106a9 0x183a575c30706a9 0x293c4a58aed83e2 0x2bc6028835695df))) (q (q (w 0x1e417883f306ad 0x2bce34688ae80f3 0x25e257ac41d05a1 0x12dc45c4af78c02) (w 0xa9c3684af98ba6 0x142257ec4db15f7 0x5c257fc345074a 0xf1457f4b018e2a)) (q (w 0x2af60fb8abc95ff 0x14ca544ca89057d 0xd1216cc2d90b86 0x2a3c2844b03861a) (w 0xc76026831c951f 0x171c17487330ecd 0x1cce21581bf004a 0x2c162e182e31151)))))))) (q (q (q (q (q (q (q (w 0x1aba583c1b50401 0xe7c2a94b098d1e 0x2a3e5478b0b8746 0x1142586c4d90a11) (w 0x6f40b84b0f89ee 0x2a7e33d8a9e9623 0xce251bc58b146d 0x113c19b4b138772)) (q (w 0x130258ac05f076e 0x252260c4c706da 0x131e05380a90056 0x228258bc14f0df1) (w 0xf8c28c4b198c6a 0x2c762f388e49637 0xace15981ad0569 0xcc1cb81290129))) (q (q (w 0xce05180a9038a 0x1482094c3b70675 0x19f44be42b580e6 0x2c8637686ba963f) (w 0x10e2591c4c90889 0x173435d4b25895a 0x2ca62dc8aa8964f 0x2ca24fec05313f9)) (q (w 0x16dc2994b2984fe 0x2cb607d84549657 0x2cbe3f285750fd9 0x1882598c0550a41) (w 0x1cc1684b3387ba 0x17a41868552966b 0x294438a8a44861b 0x2cde17281710a16)))) (q (q (q (w 0x2ce63ee85730fcd 0xba637b872d05d1 0x1f9c396c56f0fd9 0x2cf626a85029677) (w 0x1fb24f2c9e51141 0x37c2904b3f8af6 0x13542844b4181ae 0x148c2a24b438292)) (q (w 0x2d1e20a8456968b 0x29ea5a4c5ed0d95 0xeb41d74b4b837a 0x10da1d6c5ed0616) (w 0xb7429b43af882a 0x2d3e1798436969b 0x1b025a8c4190a41 0xfe43184b53895a))) (q (q (w 0x3fe07f8b4696ab 0x2d5e28f85690a69 0x2a161418a850581 0x10ea5acc3f90a31) (w 0x260a5adc4370076 0xfe42884983828e 0x39c17a843896bb 0x2d86192855a96bf)) (q (w 0x1b525b1c6790c0e 0x255a5b2c6790bf6 0x144a5b3c2c9058e 0x24408e4b698786) (w 0x13c41f185128123 0x180427a86da96d7 0x24ce067893296db 0x115a5b7c2f706ad))))) (q (q (q (q (w 0x7340bf4b718cfe 0x238e33f88e296e7 0x2baa5bac2f30879 0x19a450f4aeb8b66) (w 0x4c4015810c943f 0x295c22a402b81be 0x2dde33a868894af 0x2de621d838f0879)) (q (w 0x14125bdc32f0d89 0x17942a94b7d8292 0x19d42c3868896ff 0x2dde2c08b768b0f) (w 0x11525c0c4ab0871 0x114a5c1c45100be 0x1bbc34443318662 0x17342a246778cee))) (q (q (w 0x2e1602e84568ddf 0x1b625c3c1550a29 0x150a576c6d515da 0x3141154b8985e6) (w 0x2dd63368b749717 0x105452ec66914b9 0x19a407089b8971b 0xd6a5c7c4151373)) (q (w 0x199c5934b91865a 0x148c0c48a04964f 0x19545c14a05865a 0xfbc2894b938c96) (w 0xfbc1778356972b 0x2e661798438972f 0x23c40094b9b81ca 0x106421d48f188b2)))) (q (q (q (w 0x2e7e0a582c0973b 0xcc25d0c1e30c59 0x1f43e1433181f2 0xcac5cb88f08f87) (w 0x1782478c07301f2 0x10645ba4b9783a2 0x2e9629185489747 0x27ea5d3c4ed124d)) (q (w 0x1a7c23a49fb8cce 0xed436d4ba989de 0x21c1ae4bab8766 0x10dc32a86ba975b) (w 0x2ebe33483870716 0x158a5d8c07d06ad 0x187a5d9c67f0652 0x2e0a5dac1ff07b6))) (q (q (w 0x10744714bb78836 0x2eee0b585469773 0xaf25dec6050c51 0xecc1ab4bbf829e) (w 0x2f0607c845300e6 0x11425e1c0730219 0x52415e4bc58672 0x2f2617983ae978f)) (q (w 0x1f625e5c41b08a9 0x2dcc2a14bcd8496 0x2dce32386590a92 0x2e8a5e7c3f906bd) (w 0x16dc3104ba381b2 0x1bb447f4bd18d86 0x2f56341824497a7 0x1a642e686e10d75)))))) (q (q (q (q (q (w 0x19a421b4bd78cce 0x1b8c45c4bd9895a 0x9843604bdb895a 0x2b760a18adc97bb) (w 0x21025efc6831379 0x11dc3614be18282 0x2b0e27a8ac297c7 0x203a0e5c1cb02fd)) (q (w 0xe441834bcd979a 0x2bda183c3550b66 0x2bde373836907d2 0x4c00680170ead) (w 0xcd457a485590aa 0x2bd633f845308aa 0x2f9606b80df0ead 0x25842ff82050c51))) (q (q (w 0x15419d4be78d82 0x2fa61aa835f0772 0xd9a5f5c6790ab5 0x2aca5f6c38508be) (w 0x1a044b34ab38cfe 0x17ec33c856292cf 0x2fc601e817e97df 0x154c2ab81dd02bd)) (q (w 0x2fce29187da8aaf 0x1c0a186c5710619 0x266a5fac0c901a2 0x106c5d34bf7890e) (w 0xfbc0094ba78942 0x15ec4454bf987c6 0x248458f4bfb8ae6 0x73c13081b0963f)))) (q (q (q (w 0x2b8a5fec6bf0d76 0x8aa448c891001a 0x19b45e447bd8f7a 0x19ec20d8b0e95c7) (w 0x24d63468934961f 0x14225e4c2870d5d 0x114a5ffc3d9028e 0x16145f94c0181f6)) (q (w 0x23ae25588ea97e7 0x183a601c1bd0d61 0x8a2602c1f3077e 0xc7a143c2871806) (w 0x1cfc34b4c03873e 0x139c1538930980f 0x302607d84569263 0xa14605c1410579))) (q (q (w 0x303e2798c00981b 0x27a2608c2850579 0x2f8c21449e98316 0x239e473844697c7) (w 0x25f20bdc17b043d 0x1b0a609c5fb0cf2 0xb0423b85b704de 0xf740a8850b0c42)) (q (w 0x148c54e4c1583fe 0x305e1c18344953b 0x2b6260cc3910605 0xee419b4ad9830a) (w 0x177a60dc7db0aba 0x299260ec39903a2 0x21c0864a65890a 0x30861d9851a983f))))) (q (q (q (q (w 0x1272611c6930c7d 0x18d44ab4c2586fa 0x27a2551caa3073e 0xf0c28449e98d02) (w 0x30a6184835a984f 0x2ee2615c27d045d 0xf41814bb981ea 0x174c1fa8630985b)) (q (w 0x5641ff8518985f 0x30ce20a8a1e9863 0x4c421c866d14d9 0x92c3da4a6d8876) (w 0xb2c0b047af8f5e 0x1d06165874082c3 0x304a3dac399172d 0x1b9c5184b978dc2))) (q (q (w 0x28de33c8a369463 0x2eba609c66d169d 0x1a0c07f4baf8712 0x2fb62d38bec81ff) (w 0x1df256cc58b15b1 0x15a452f477d894a 0x2a2e2b58a8a94bf 0x2af2582c4911609)) (q (w 0xdcc57b4abd828a 0x16be37385ae86e7 0x292a519c6e31465 0x19ec5774a4b8b4e) (w 0x2a960da8aa495df 0xeb2572c1fd15c9 0x19e455843ad89c6 0x2bde2c58be69563)))) (q (q (q (w 0x157e2af864d0ac5 0x2b322b1c37d1571 0xf1c1d64ab98922 0x276e05989da875b) (w 0x2b3623c848506cd 0x242256dc01715b5 0x19a425d80e90882 0x1b0460e813081d3)) (q (w 0x24260b7822c8883 0x252a174c7af05d1 0xe3c6164be78dc6 0x10b45fa8acc983b) (w 0x154a61ac7af12b2 0x30e628f8c378622 0x1b02440c881155d 0x30c2147c5d5051e))) (q (q (w 0x1140af4aaf89e6 0x30c61888448808b 0x116e33d841b08b5 0x2636248898d0851) (w 0x1ebc37b870901a5 0x5360a6850a81a7 0x30ee26d84d510d9 0x28a444185791099)) (q (w 0x25564aa89f0987b 0x51e0a181470ef5 0x14522d8c5b113a9 0x12d436149d59842) (w 0x74c0ee861e9843 0x2d2631a8b48987f 0x31061f184f50a2d 0x186c30f81b91495))))))) (q (q (q (q (q (q (w 0x17403084529887 0x14402a8452988b 0xe0c2de8902988f 0x31263d785370a6a) (w 0x312e33f832913b1 0x313634984dd0d95 0xd12627c73d063d 0xfac0064c518af2)) (q (w 0x176c35d4c5387ee 0xdf42824c55905e 0x1ebc4c44c578a12 0x43e3d7810e9313) (w 0x1bda2f8c7af0be1 0x1ebc00246f78f5e 0x25363d7894c800b 0x1bf2381c7af0e05))) (q (q (w 0x1ebc2a646fd8f5e 0x1c8e3d787228a9b 0x1c82392c7af0e49 0x1ebc37d47218f5e) (w 0x68e3d781a28df7 0x2a32208c7af0821 0x1ebc4814a8d8f5e 0x29fe3d78a7e9207)) (q (w 0x1ef253ec7af14f9 0x1ebc5fa47bd8f5e 0x2fd61e289028f5f 0x207262cc0ed088d) (w 0x317640d8c5b8ad6 0x1d5262fc24b104d 0x318e6128c618e3e 0x2f1a54ec5831539)))) (q (q (q (w 0x15343914c65854e 0x153438d815e98cf 0x240a38dc0ad150e 0x31ae1ef8c6983f6) (w 0x1572636c0f1088d 0x31be29181870b0a 0x31c6390871902bd 0x301a639c4e30da1)) (q (w 0x2a3631f8a8d08c6 0x5c00680130ee9 0x1c0c1b3477590e6 0x1a0c07e845490e7) (w 0xe241ab4c07883a 0x2de45ad802d18eb 0x73c0984c7785da 0x5944c74c7983a2))) (q (q (w 0x311462388d8931f 0x3ec5ef48d981f2 0x1c043a8849897bf 0x8ac011815c8933) (w 0xe8430d415d8452 0x1112622c5ed0d96 0x1d0263dc4e30616 0x31f618883130f5e)) (q (w 0x31fe0d281ad0529 0x34a640c16d0451 0x132c3a14c83815a 0x75c2fa4c8589a2) (w 0x125406789b2990f 0x322e49086de9913 0x2df2646c2d710e5 0x38c21c4c8f890e))))) (q (q (q (q (w 0xb41ab4c9185ea 0x31ba649c2f50872 0x160c5c44c958d02 0x325e2bf855c9713) (w 0x32662ae80610ab5 0x326e3a18739063d 0x1b3445284e10be1 0x327e2e08902993b)) (q (w 0x2692627c703189d 0x1a042b282450612 0x15145f88542934b 0x328606c82ce97e3) (w 0xb3a651c1411291 0xb3a05ac03b016a 0x54c08680df01ae 0x19a420a8b5a994b))) (q (q (w 0x5244a24ca7895a 0x32ae23b84289953 0x10c2656c4f30de1 0x6fc29a4caf844e) (w 0x9fc15d4cb18376 0x32d60ef89029967 0x32de138827b0e49 0x2f1265cc08306b9)) (q (w 0x1b9c3134cbb9706 0x279618889e4997b 0x32fe347847f0d55 0x1dc25c2c0611709) (w 0x5ac1144cc18e4a 0x33162f589029987 0x8ba663c68d0d59 0x16ec4814cc982d6)))) (q (q (q (w 0xb742164ccb8b7a 0x14dc5888532999b 0x333e37d87629623 0x144a668c2a11581) (w 0x117c3554cd387f6 0x9dc3564cd58d1e 0x6dc4814cd78d22 0x336e00d86fc99b3)) (q (w 0x23b266ec1fd0575 0x12142854cdf85aa 0x9c40fc890299c3 0xdf430d4ce384f6) (w 0xd12672c5bf0d56 0x1c8a673c3a1074a 0x22ba674c2a50542 0x10244c64ceb93d6))) (q (q (w 0x1fae12587ea931b 0x2082676c695115d 0x39c4da47eb8fd6 0x26d631985549043) (w 0x240a677c5e713a2 0x77c2aa43a38746 0xf344814cf183b2 0x237267acabd19e7)) (q (w 0x18f44b748dd85ba 0x34437e496f9266 0xeac1d0861e99ef 0x33ee3718a4099f3) (w 0x10a2639cce918e5 0x2392171c2e31536 0x2a6e2718445074e 0x1c7e38f87550935)))))) (q (q (q (q (q (w 0x2c2267ecc030889 0x11e43a14cff88fe 0x111462b8505073e 0x1f8a680c4090a12) (w 0x1a2c3654d0389aa 0x1a5c31f4d058d86 0x9ec0b6822e8d2f 0x16241fc83549a0f)) (q (w 0x17342c986309a13 0x343634c8b269a17 0x343e16f830b10e5 0x21ca12ec25d0c7d) (w 0x33606684810926 0x34462d685ab0c7d 0x186a689c58917dd 0xd9a68ac39f074e))) (q (q (w 0x1b4436783a70d26 0x1a4c1d3871e9a2f 0x308a68cc6cf0da2 0xb7416b8d0f18fa) (w 0xd52611c0c90812 0x1b4263ec3f90b26 0x4d42844d1b8bde 0x1b3a68ecd17073e)) (q (w 0x2b3234ac69504b6 0x347654b84851a3a 0x4d609a837b1a2d 0x15fc2fd852317d5) (w 0x348639f81609a3f 0x1a5a691c30b0622 0x1a5e1858d230e7e 0x912692c15511f1)))) (q (q (q (w 0x11fc3a14d278cfa 0xa8c3904d298922 0x76c09e4d2b853e 0xe04174413d83b2) (w 0x1ac20edc42b085a 0x97411542e98706 0x348c68782130d2e 0x2b343d7842d0812)) (q (w 0xc2c2048479090a 0x202c5eb880684bb 0x278234bc80d1002 0x173447f826f1992) (w 0xb5c1898d0e9a47 0x112407887ae9a1f 0x102416b8d0f06ce 0x137e27284df0192))) (q (q (w 0x72a692c4b51a49 0x34be2a58d2d806a 0x1452698c0f10891 0x84c3814d33896a) (w 0x148c2fd8c969a6b 0x137c4a94c978cf2 0x13941b344df81a2 0x34c269bcbcd0f5e)) (q (w 0x44a98d318626 0x34ee32985429a73 0x34f640c86ed1045 0x2f9a063c0c70199) (w 0x150a066c6790c12 0x176c0bf4d3f8afe 0x34fe2918d3e9a83 0x1e0a0d8c7eb0361))))) (q (q (q (q (w 0x1fac49747838fd6 0x25863f58960925f 0x25e24a8c7eb12a1 0x1fac49049798fd6) (w 0xa2e3f5828a9243 0x4a006c7eb0019 0x1fac00b40138fd6 0x20ae3f5882a802f)) (q (w 0x23c2565c7eb1595 0x1fac5fe48f18fd6 0x2c7e3f58b1e97fb 0x2fe257bc7eb15ed) (w 0x1fac6294bf98fd6 0x2b6e3f58ada98a7 0x263a645c7eb1915 0x75c2fb47eb8fd6))) (q (q (w 0x263e00687768bef 0x350e5e680f11905 0x177a063c0c70859 0x2b1c361839918f2) (w 0x5c3b64ac78262 0x19ac5634d45801a 0x1dca563c2910d32 0x351e00680170026)) (q (w 0x3526043859d179d 0x263e00b8013131d 0x16540ba85d10a89 0x5d42e885469a97) (w 0x5c2904d4d8b2a 0x188c2204d4f801a 0x1b04320866717ce 0x188e28b86990d7e)))) (q (q (q (w 0xfa2abca870aad 0x14c40b94a878116 0x354e13f86b09aa3 0x8a26aac7f5104e) (w 0x16145d24d578c6e 0x154c2c2881c974b 0x206c1d283ab0a8e 0x8a40b5853109be)) (q (w 0x1abc67f86370c66 0x1fd46aa827f0b6e 0xb54215880f0fae 0x356620489130852) (w 0x10a46ac83831aa9 0x1c8a6aac4091226 0x209a6acc27104f6 0xa143c94d559aaa))) (q (q (w 0x35761248d549ab7 0x14c46afcd570d5d 0x1f546a9827f1ac3 0xd243ee4d638496) (w 0x151c02187e70b06 0xeac0b584490aa6 0x137c11483a50742 0x33fc69b86370c66)) (q (w 0x9fc2db83830d5e 0x29dc3ea87e51aa6 0x10a46ae8d6305aa 0x92c6aa88bb0812) (w 0x21c41e44df9aaa 0x29de62f87f0907b 0x17342a344df89be 0x147c29b4d558b2a))))))))) (q (q (q (q (q (q (q (q (w 0x23404785de9abb 0x1122046c1310d86 0x34ca614c0ed1852 0x1b8c3cb8d3382aa) (w 0x13243fa8819019e 0x137c20489130856 0x1b8c6994d6389aa 0x358c4144d338fc6)) (q (w 0x359637087ec9ac7 0x1f8a6b3c1551229 0x34cc3c94d698496 0x243c067824b1a67) (w 0x137c26484d51176 0x92c3f944df9ac6 0x2e9226fcd6309be 0x188a6b1c66f02ee))) (q (q (w 0x240a311c6e312c2 0x14c469c4d6b853e 0x81410481b09a73 0x8ac1388a8c9adb) (w 0xb9428f86fd0426 0x35a440c4271885a 0x240a6b7c4d5151b 0xaf410881b50546)) (q (w 0x33c499822f0582 0xb026b8c14104fa 0x9fc5568abd18d2 0x2ea400b4c698922) (w 0x245c1f180b9017a 0x307c2c7835d0202 0xc6c409881d010e 0x3c422483090626)))) (q (q (q (w 0x110c0628d370082 0x34e438140bd8812 0x18dc10980270d5a 0x2f4216822b045e) (w 0x124413f84e506ce 0x2f3422f84770812 0x137c4878d6f1ace 0x1b8c28a40bd8fae)) (q (w 0x11dc26480bd104e 0x2f626f8d6f1ace 0x34d2189c14518d1 0x34dc216822b05be) (w 0x13941b384091a62 0x334c3ee431b979a 0x9fc18d824b0efe 0x2f3427283130922))) (q (q (w 0x359c264847708be 0x2f426f890f1ade 0x290415786228627 0x19f43d887f10dc6) (w 0xe0421680c50496 0x2f418984e50e3e 0x117c23b84c90812 0x35bc6b38bcd09fe)) (q (w 0x35c205ec91509be 0x243c5e6845f09ca 0x2f626f80bd0926 0x1fcc189c24b1051) (w 0x97205ec0bd0637 0xee436a44df85ba 0x25f41dd84fa98d3 0x17543c14d359482))))) (q (q (q (q (w 0x34e62ce835a9a6f 0x97418584df1869 0x1f5212ec4870812 0x30d63eb84df8492) (w 0x6269bc6e11a6d 0x35be00680170026 0x2f45be848714ed 0x277c10c8ac89ae3)) (q (w 0x179430187e70362 0x1f944908b1f172e 0x1ec43708d0d1a6e 0x17ac2aa49df8cfa) (w 0x9ec4818113027a 0x8b43c8822f0422 0x1c343d7842d004e 0xe7c52286fd1936))) (q (q (w 0x5245a180ef1a02 0x2f343eb89df0fda 0x1024222804b01da 0x121423c8477114e) (w 0x9745be84890f26 0x102422288a70096 0x2f3405e8b7d121e 0x52468041139ae2)) (q (w 0x2f3405680d10dfa 0x4f620484450096 0x326c2cc82711035 0x34041e1839f06b2) (w 0xb5422283090a12 0x21c1258409085a 0x92c4094271979a 0x4f40a4827106b3)))) (q (q (q (w 0x974242848708f2 0x102422288a70096 0x44c5e68b7d121e 0x1b9c5b24113817a) (w 0x9c60fa88fa84bb 0x31a386c2d51a91 0x1204204830b1a1e 0x1e4669582bc818f)) (q (w 0x343c356853103b5 0x10b431b8213004e 0x33fc204822b045e 0x2b26125881891f7) (w 0x3202680c1131519 0x17945da4c8184f6 0x1b745f9888c9a1b 0x33606686228dbb))) (q (q (w 0xc2c6878d290851 0x7ec69546238812 0x34de0a282c1057a 0x1f743bf81551271) (w 0x5643bd49398f26 0x307c1ac4d7182aa 0x3b469b89391ae2 0x34437e8623018a)) (q (w 0x9fc67f88fb0192 0x12c5e6840913a6 0x9642d887e68c47 0x7f449c87230622) (w 0x179430e81ff03f2 0x16dc63c87ed163e 0x12d40aa878313be 0x1f5c3f887930dc6)))))) (q (q (q (q (q (w 0x356469b42598f62 0x6144b045b1957a 0x161429188f50ac2 0x23ee33c84b50cce) (w 0x80c50181ef0151 0x258414987eb0c12 0xf843098441051a 0x2041a5837d0786)) (q (w 0x16c43db806b0f02 0x23ec40d898b12b2 0x12d4188830b103a 0x209c3cb88130dc6) (w 0x31418484090f6e 0x1d3437e854d019e 0x34400287070f5e 0x307c12580c9179a))) (q (q (w 0x188c07682591ace 0x3442a680cf018a 0x9665e680c90096 0x1112066c4b50199) (w 0x2f4453840904b2 0x966089890f1a02 0xea439181f7013d 0x1d0c683806d073e)) (q (w 0x153437e81db0e0e 0x8441178027000a 0x24cc13e8481018e 0x2f343c9877f01de) (w 0x10b421583810096 0x341c3c8406d8812 0x343c01386fd03b6 0x9f42408213045e)))) (q (q (q (w 0x2f3409f8d671266 0x1024216842b0096 0x76e0098d4e813f 0x34cc3ee84f513da) (w 0x1dac2fb43a98dc6 0xcfc002861b0c42 0x11741d4831105be 0x1fb42db8d150e3e)) (q (w 0x2f343c989df0f06 0xe0423b804b01da 0x1ec412c842d0856 0x111431187f10dc6) (w 0x243c05e88a70812 0xd5a089cd010226 0x1b43ee808307f6 0x44c08f8141018e))) (q (q (w 0xc245e687d701de 0x10b416a842b0096 0x10242228259013e 0x243c68080bd114e) (w 0x31e0098d4480db 0x27b427781138496 0xd643718c410a2a 0x10ac23b83a998be)) (q (w 0x1b7441343e18812 0x262c47d881c8bef 0x17dc12587970f6e 0xc241f0833d0622) (w 0xea21f0c409085a 0x24cc24082131a1e 0x2f3404f806d07c2 0x2f445384450c46))))) (q (q (q (q (w 0x10b421584771a02 0xc6c487840904b2 0x18a204fc4e700db 0x201c40088c70b2a) (w 0x96616f8c8c817b 0xd2a1d4c5ef0d99 0x1a4c38f43e186fa 0x31ba2fbc31713a2)) (q (w 0x9a63408bf304d2 0x8bc0de80271aa1 0x187236ec27f0d5a 0x1bf4694474d8bde) (w 0x10b421480c901a2 0x34a438986dc8f07 0xe9c3c1868d084e 0x2f34222804b11ca))) (q (q (w 0x34463346dd8812 0x10ac5e486950192 0x12c0ef86dd117e 0x2f34453844511ca) (w 0x1b4204868d114a 0xf8236ec09f121e 0x16c41f0cd1700d6 0x1c1c60f8813054e)) (q (w 0x153437e870302aa 0x3440258797000a 0x111406280c9019e 0x102445380ed085a) (w 0x2f3404f890f00da 0x4f421647838496 0x92c3c18819114e 0x4f604f890f0812)))) (q (q (q (w 0x34402587031a39 0x229c21684450192 0x243c0368409179a 0xa9c68c4783813e) (w 0x20061c082c50f23 0x16542e686671a75 0x2f8440048c7964e 0x27c204844500da)) (q (w 0x111419f8b43121e 0x1b4219fc09f0812 0x3192400cce90be2 0x1c7c39f880104f6) (w 0x200618b8381058a 0x326c47dc39f1685 0xcfc09e48019002 0x1c643a149598dba))) (q (q (w 0x147c2408cf102be 0xc5c2fb890b19de 0x163c2cc881d1036 0x1114184804b06b6) (w 0x13fc6a48823114e 0x1b7404f806d0812 0x4f41c082c505aa 0x92c4ac8813010e)) (q (w 0xb1454c8800862f 0x12c24484790702 0x206445384450bef 0x1b42048959062e) (w 0x4f436e809f121e 0x4e4233413d8496 0x308c12c8d170c6e 0x32421482d718f6))))))) (q (q (q (q (q (q (w 0x10ac222804b0f5e 0x15342d843178812 0x55460f46dd8dfa 0x1c645be88188e33) (w 0x33c3cb83171026 0x229c45d80ed018a 0x92c5e6809f00da 0xf8209ec90f027a)) (q (w 0x1415385b10e0e 0x3443d786fd0a9a 0x188c19f842d0192 0x12c3ec890f00da) (w 0x4f44538409088a 0x1b7449c433f813e 0x20d406280c901a2 0xf8607687d9085a))) (q (q (w 0xf841c08be10f21 0x1f64487806d0c46 0x229c20484450096 0x4f419f84ff013e) (w 0xc5c2d88938867f 0x33c06886fd0a9a 0xcfc21580c50192 0x3b43ec890f00da)) (q (w 0x229c20484450096 0x5ca18bc09f027a 0xcfe116822b0376 0x343c56682130e2a) (w 0x102463d82df05ba 0x1e0c2fb842708f2 0x11143ec806d090e 0xc5c3f1809f114e)))) (q (q (q (w 0xb7e09e890f0812 0x141428187af0269 0x1f8c16f84290856 0x1f64487806d062e) (w 0x229c20484450096 0xd12036c09f027a 0x20ec036409f86fa 0x4d61578bfc80db)) (q (w 0x151c09ec7b5007d 0xc5e1c0871e85bf 0x15721bec175043d 0x13545be43e18bfe) (w 0x16c61ff851a8a9b 0x2c9a2fbc2d51335 0x179c4f546238dda 0x17342ca85448dbb))) (q (q (w 0x1e462ed81b08f07 0x1512400c9970dfd 0x13f428848359832 0x1aec1b4836d0716) (w 0x29d43a648bb905e 0x151401d8c189273 0x121c215403b8a92 0x265e2df8c9e92b3)) (q (w 0x277e25184b3002d 0x10a24f5c6331891 0x1b9434449ed8812 0x7c44b04a038ce6) (w 0x181c33c8be6959b 0x173c17785469833 0x35b430180bc9847 0x1a943d9828d12c2))))) (q (q (q (q (w 0x12c44c740bd8c26 0x264414d47b38942 0x1d32620c27f131f 0xc24222474d83f2) (w 0x319e2f2855e9893 0x151a637c31114bd 0x4f42cc817905ee 0x28fa09ec17905ee)) (q (w 0x19342a44027804e 0x17b44814c8d8c82 0x124423f8902993f 0x333e66785c699df) (w 0x146a67eccfd0a05 0x5b44814d0187ea 0x319e1848c669a1f 0x281268ac15112e9))) (q (q (w 0x80c0d84a058b32 0x1d246394203840e 0x81e18b849b0bda 0x23d218bc1ff1665) (w 0x1e0a24dc4b512c2 0x1d2633386230ca6 0x2b6a599c2a71215 0x231c34d83e907ea)) (q (w 0x1d2631187490fee 0x1afa3fbc6151195 0x33c3d64c7392c2 0x58c3c187cc9a2f) (w 0x19d42c686889a33 0x347631d85528b1b 0x1a6436b83bb1481 0x96616282589a67)))) (q (q (q (w 0x2482344c5970d11 0x189a69bcb970baa 0x1adc0984d458bfa 0x1ade2a48543006a) (w 0x1b3c2f785ed13d5 0x1ada4f5ca990da2 0x1ade33382f701be 0x199c2a18d410a91)) (q (w 0x353e02e85609a83 0x10ac67e87af0e79 0x199c3774cfd8812 0xb5466485488ddf) (w 0x21d42ba886e9993 0x359e304855c9aa3 0x35ce17b81791749 0x1d4a685c3f91a15))) (q (q (w 0x1d4e00b800d0026 0x8ba6bac56b0fcd 0x21f2297c8ed0a5e 0x359a441c8830ade) (w 0x359e33c81b10fd6 0x18a24aec2ef12b9 0x11d26bbc5d50386 0x35e63238643022e)) (q (w 0x2c7a5b0c5fd16c1 0x25841498d7b8c06 0x2fc40e485449afb 0x2fc40e085449aff) (w 0x1a6c25486c29b03 0x1a7456981b09b07 0xecc3134d858ca6 0x12a44598603018e)))))) (q (q (q (q (q (w 0x1e5c4b0828d097a 0xece2e687b71052 0xae098802b0395 0x25f20e5c57f1689) (w 0x7941064d878c1e 0x1e420f2c0ab0146 0x1cfc674420d8d3a 0x36261bf8a4a8f23)) (q (w 0x1b026c5c38b105d 0x8364b086bf041a 0x2ff2699cd331b0d 0x98414a4d8788ee) (w 0x1a6447a8c551b1b 0x2c7e58f87d69b1f 0x24126c5cd8b0d75 0x1b2430f49058d16))) (q (q (w 0x364e0fc8d589b23 0x27a2106c4b50419 0xa4c5f84d958c12 0x17a466242938d72) (w 0xfcc047839a8bd3 0x33162ec82ef097a 0xac041821f0125 0x1fba015c131021a)) (q (w 0x11cc2104d979232 0x259c13680c18182 0x55406644218432 0x2f960708be4819b) (w 0x2a7222dc4f708b5 0x164c6114a9d8cfe 0x2dde3318b769847 0x2aba561c6e31585)))) (q (q (q (w 0x1bb46174aaf8dce 0x34963768d24985f 0x1a226ccc15919a5 0x199c3c146898cc6) (w 0x34660b48d188f07 0x2b4a685c6ed1a15 0x16245b04ad38d02 0x2536164894c96c3)) (q (w 0x34a53ec1b914f9 0x15bc50840d3979a 0x322e33e8c8a9423 0x313a641cbcd1905) (w 0x1fc09e4c4f858e 0x4f63708d7c80ff 0x254a106c6670419 0xb1c64d4953858a))) (q (q (w 0x265e2d389969937 0x17a2665c5a71995 0x1b8405e45a98b52 0x17a654b8988817b) (w 0x3462083c1071851 0x15b461c49898cce 0x30e61448c889853 0x163205ec2910179)) (q (w 0x156a148c6610dd6 0xfac0ed458d8762 0x280e50187f29913 0x91268cc4e71665) (w 0x365a6bec64b0cae 0x34ec3614d9b904a 0x187269dc47705aa 0xf8c0064d9d837e))))) (q (q (q (q (w 0x27e43684d9f87de 0x368623b854c93f3 0x9142b28b151915 0x36540c586090b06) (w 0x19f429184210362 0x7a464b44219242 0x368e03a810c8c13 0x1fd46d2c0cf0f2d)) (q (w 0x345e68b880c9b4f 0x36a640180cf0f45 0x1c922c3c6e90b0d 0x1082374c1fd03f2) (w 0x35d43f244218432 0x23b469d842a9aeb 0x34ee03685670812 0x36ae5628921172d))) (q (q (w 0x1f746d6c5790fc9 0x2cfe59f87dc9b5f 0x35dc2ae86450d79 0x17ec49082370baa) (w 0x1a0434c86e1172e 0x102447d8956846f 0x121423c8c9a91f7 0x1024223804b19fa)) (q (w 0x134c4ab88fb19fb 0x2f843d048fb8812 0x21fc47d87e31a4a 0x1f746ba854f179a) (w 0x366c03687d51b5a 0x33c13e852e8f43 0x23ec3f18d25122a 0x8dc3f987a10fd2)))) (q (q (q (w 0x1ec42b382490faa 0x1f746ba854f179a 0x14be6cd806d1b5a 0x14bc3d0c91304ad) (w 0x2712297cd9b0d0a 0x11dc361887f8d16 0x2fc40e487f30852 0x1ec42048249046e)) (q (w 0x148c2a182d50396 0x159c29785cd0cce 0x199c5f1423780da 0xe1c18149138b9a) (w 0x25ec3158be3869a 0x17fc1f0855b031a 0x244c325869d0362 0x8dc12b817b0462))) (q (q (w 0x72c2a182d5007a 0x1a1420484230a46 0x366c03687b10ace 0x5ee29785cd0cce) (w 0x4f4487896d1229 0x1b845eb89fb08ee 0x14bc3d884090d32 0x36a466f8be8846f)) (q (w 0x1bb41fc8d250c4e 0x200c44488fb0fc6 0xcf45e685670886 0x25b66cd806d1672) (w 0x134c4ab855115f5 0x337a4bdc06d0812 0x189c48a8be9019e 0x1f8c37683f91a4a)))))))) (q (q (q (q (q (q (q (w 0x1fcc4b6890f12f6 0x159c2218249046e 0x5ec59c852f0b9a 0x1a143d08d9b00da) (w 0x10840d8417b9b36 0x150c6c18ada846f 0x258411b85db043e 0x365434c85230cce)) (q (w 0x12846c78a40843f 0x1f8c37181db09de 0x2d8c10f87931376 0x25743d884230886) (w 0x199c2b38b3f0a46 0x1cb43f38681165e 0x87e6cd806d0faa 0x8de2698a9711f5))) (q (q (w 0x33c13e8cc911d9 0x1582210c06d0ace 0x14540c584c91892 0x1b42b38409041a) (w 0x14be25a86810a46 0x1f2c47680c50055 0x159c35b8d4105aa 0x1e4c0aa852f096a)) (q (w 0x1f8c33385230842 0xcf43ea87f3046e 0x92410f8bcd167e 0x5ec597872d0fce) (w 0xa4c6cd806d0f62 0x10843c981550a5e 0x87c3f982370fc6 0x1ec42b382490faa)))) (q (q (q (w 0x2cfc19e8667179a 0x2cbc39687e70a46 0xae6cd806d02f6 0x5ee2648c4917d5) (w 0x200a015c02b0fad 0x1b41d3855119fa 0x7245f8421f858e 0x8da149c5230396)) (q (w 0x27e42224237979a 0xb3a297c2a709ce 0xe7c67e46b7865a 0x30ec2bc8b43088a) (w 0x221c44a883f101a 0x21ec03684090886 0x35b40d58d668f97 0x17ec0bd8b648357))) (q (q (w 0x10243e586990dc2 0x366c2a7806d0ace 0x941ce8c4e82f7 0x10a427d80ad0682) (w 0x2ff423b84690856 0x1114184804b15b2 0x2e5c5b284c9088e 0x19140b487cb0dc2)) (q (w 0x110c0bd864d0ca6 0x153c015806d0812 0x349468b417b9b36 0x13ec38688ec89f7) (w 0x366c015806d143a 0x2ff425880c689f7 0x2b640b281870c8a 0x11141848bef17d6))))) (q (q (q (q (w 0x19e456184c909de 0x1a645cb85fb16ca 0x10240bd86ed09f6 0x5ee015806d0ace) (w 0x31b462b839f1935 0x5245a18a51088a 0x15ac444887109aa 0x13ee03684090af2)) (q (w 0x1f2e6cd8c5b00d9 0x206a41fc24b0055 0x5ee0bd883f0f96 0x1f2e2a782371031) (w 0x1fd440d806d0af2 0x366c0bd802b0496 0x10a426489e691f7 0x352418482d5088a))) (q (q (w 0x28ac20483f9107a 0x366c015883f00da 0x23ee47d896d8dda 0x13ec43e897b10dd) (w 0x25b46cd817b11f6 0x26ec4b087ac82f7 0x2b4c6c2887b1226 0x262420486811472)) (q (w 0xb54015837d0c26 0x199c2e685230a86 0x20a227dc06d0ace 0x1024214847717ae) (w 0x325c0ca88ac90df 0x173433381cb0dc2 0x203427d886e90f7 0x1734291854305aa)))) (q (q (q (w 0x21ec03685670cce 0x14ba27dc02b02f6 0xd0c5a1452f8d02 0x14bc3e5881912ae) (w 0x243403685670812 0x5ec291802b09f6 0x173425a8af689f7 0x14be37686131312)) (q (w 0xc0c56d83f91a89 0x14bc3a484a10962 0x150c0bc84fb0dda 0x159c21185230396) (w 0x1734333802b00da 0x21bc0bd44fb82f6 0x2f5c1d988088a5f 0x150c32688290dc2))) (q (q (w 0x159c4dd852f05aa 0x5ec2e6866700da 0x18c21d9c83f1032 0x53c16081f5130a) (w 0x2f423b826f0f2a 0x1a5c3ff86e11012 0x159c35283b3101a 0x1734333852700da)) (q (w 0x2f6015861302f6 0x2d0c3688343043d 0x134c4ab8a97054e 0x355210fc06d0812) (w 0x9bc16a822f02d6 0xac2048d3b085a 0x11121d9c5cd0cce 0x139c368852f8aa2)))))) (q (q (q (q (q (w 0x102410f8871054e 0x2f605e84fb00da 0x1e5c2b98d251025 0xecc067824b103a) (w 0x5ec0158d9b00da 0x20f210fc0bd09f6 0x8343a487b30772 0xfe46858627040a)) (q (w 0x87c40185730ff2 0x262427d80bd0dda 0x1b42b3817b0b9a 0x93c309802b1b36) (w 0x93c01540bd8056 0xa2c52a81b082f7 0x15ac424420d8cd6 0x15cc43e421f8af2))) (q (q (w 0x282210fc21f108e 0x5940b487d30bf6 0x5c00682d28767 0x28b444144fb8026) (w 0x194c32286be8aa3 0x1f342ba87c48d2f 0xac1258a188e93 0x1ece6cd80bd00da)) (q (w 0x200a3e5c1f104d1 0x264a3e6c8070ade 0x2814063876d083e 0x1a6433c8b631ace) (w 0x8dc6b9895d1052 0x1edc411857b1026 0xdf42a78667017a 0x159c3d9802b0a46)))) (q (q (q (w 0x8de41f8d9b00da 0x20623ffc83f0fe9 0x228c41f87ff046e 0x2f46cd806d107e) (w 0x33a439d831e846f 0x229c22289a10096 0x20a4103836309ba 0x8b4137827b11ea)) (q (w 0x2e942bd816b045e 0x208c40f84770702 0x1a94476842b05aa 0x2f4015806d0812) (w 0x153c407823709fe 0x148c333883f0842 0x208a103cd9b0f66 0x2302116c83f017a))) (q (q (w 0x204c414871901da 0xac11b84090f2e 0x148c333883f0842 0x15ec10380c50f66) (w 0x81e6cd806d045a 0x1e5c6b381ad0935 0x199c21082070f6e 0x148c1be883f046e)) (q (w 0x1b42b387b30056 0x1b4451883f0fea 0xae6cd883f017a 0xaa05ec0871099) (w 0x15bc424402b82f6 0x5bc3de417b909a 0x1112103cd07045e 0x1cec39f8c0308c2))))) (q (q (q (q (w 0x8de37588d4845b 0xc7e25284b703b5 0x24fc6a08039142d 0x148c25d858305e6) (w 0x257c01c843886c7 0x20b445c403985fe 0x1422210c6690d32 0x83c12244619546)) (q (w 0x22ac1d38cb48937 0x111c22588e7081e 0x1ece2698a9918ae 0x1ffe2db86151a09) (w 0x201e15e8d93057d 0x20b625084b110a9 0x20fe2918583127d 0x306a0f1c1e30361))) (q (q (w 0x33a2423c1870d02 0x5e44af486f83fa 0x5a45fe487b8a46 0x1f2c64a48838ca6) (w 0x22b66ac82068f97 0xa0613982810e45 0x21be15e886f0581 0x5bc48482e1120d)) (q (w 0x9bc15c8bd09183 0x19a425d8c7291ab 0x4c00b82cc91cf 0x23ee17f82f906ee) (w 0xb1e16382c90889 0xb263758b771061 0xb22224c9f50891 0x5a164c6610b0e)))) (q (q (q (w 0x99414a4661822a 0xdc01880a2920f 0x1c2638480d4921b 0x104237bcbcd0dee) (w 0x1e4a489c6fd01e2 0x3cc55b493f8496 0x50415e829d0a42 0x25b6340822b041e)) (q (w 0x63c122829d1815 0x92c13e896c92f7 0x36407180e1127e 0xeec289496d818a) (w 0x16942b283c311f6 0x1944fe80550696 0x1a0407b818f021a 0x261621c82d5067a))) (q (q (w 0x2d424c9c0370239 0x196419e8b3f130a 0x24fc0aa89930496 0x19a421d8419082e) (w 0x92c3f784ad0872 0x3b411d8448927f 0x1dfa11dc681021a 0x1f443f6844983fe)) (q (w 0x8ea4c9c13f02b2 0x148417f80310b4a 0x10e459f8993130a 0x10641258417080e) (w 0x92c3f7833d0cb2 0x19a4256843b127e 0x35ba11dc96d1ad2 0x63c2b28063077e))))))) (q (q (q (q (q (q (w 0x64039832d05da 0x258249fc6810f36 0x30840c785650c16 0x1542d2853f11f6) (w 0x19a40088bc313fa 0x43429081550d02 0x1954592893f02aa 0x287c20b84190cb2)) (q (w 0xc4491879a8a7f 0x2c94256853f1922 0x1e6e498875c8a7f 0x1e6c648893110a1) (w 0x14fc07bc0ed01ee 0x287c20c84ad0496 0x148229fc96d0476 0x106432e868112f6))) (q (q (w 0x32443ee479b84fa 0x12b407b824b0f36 0x18a07bca1f0832 0x3dc29f4063877e) (w 0x3de6b4823b12da 0x18e19980630ac9 0x1e5a07bc0f7121d 0x14fe414823b97c2)) (q (w 0x25d43c0479b81c2 0x4fc0ac894f1046 0xaf2491c07b021a 0xe44361826f129e) (w 0x18c0868013027e 0x248c3b6818900e2 0x193c59284ad0cd2 0x105c20c86590caa)))) (q (q (q (w 0x3dc12b879b143e 0x402031c0f70fea 0x1e6c50f84190886 0xe1c1da80128203) (w 0x144c0aa853e9247 0x159449184470992 0x105c080805f00ba 0x2c9432784070cb2)) (q (w 0x12b407b879b143e 0x3dc3fa806301da 0x76a031c0f71032 0x146c4ea877d07ea) (w 0x3de37684ad11f2 0x1afa080cbe10f25 0x1fca29fc26f10fe 0x92c07b81550202))) (q (q (w 0xfd406340f780c6 0x146c4ea877d0f37 0x21fe37684ad11f2 0x20a443f81550475) (w 0xb441668bd88477 0x4c006801706ee 0x146c4ea877d07ea 0x21fe37684ad11f2)) (q (w 0x2a3403180f70475 0xc145ec4063921e 0x146c45d8baf0caa 0xa4407181090b02) (w 0xb2411b84ad0dd6 0x24b433485870cea 0x1f7a031c44300c6 0x205401580630496))))) (q (q (q (q (w 0x72a07bc02b00c6 0x12ec22041cb8cce 0x36421d423781c2 0x129420b84368477) (w 0xedc19b42918cd2 0x17342bf82928593 0x8ac2038a6a8527 0x1c6a220c8b5088e)) (q (w 0x18e4114822b0046 0x2794450844b0c7a 0x105c32f45818622 0x59c0b483770b0f) (w 0x19d631e88a082cf 0x149414a82630cbd 0x129420b8bd70842 0x1a643348b971a6a))) (q (q (w 0x22ee13e87968e37 0x180c35f88e70e35 0x19a469a897d094a 0x6944cf471b8d32) (w 0x231c34d88fa91cf 0xe4421c48c7964e 0x1a6433488b9105e 0x24c632a8436925b)) (q (w 0x19a421f80c51a45 0x25b609e87d6927f 0x1fcc5d48265052a 0x2d924bac417095a) (w 0x17544ba497b89de 0x1fcc2568a3092eb 0x25d62e9897503b6 0x261625688b90fe5)))) (q (q (q (w 0x25d64c287b112e9 0x2b0c0b38d7b0419 0x12b414786690cfa 0x233a4c2caf90d32) (w 0x2ef40d8499f8d4a 0x194c34e837d1ada 0x32824ddc5950b9a 0x44a2d7c5af1056)) (q (w 0xfd4288411395f2 0x44c44b84fd13cf 0xc4a089c4ad0efa 0x352464882ed0b5e) (w 0x110c0898b5d107a 0x28c41894113895a 0x26ec46345af895a 0x12b4072892c918f))) (q (q (w 0x27d61688bd89377 0x2ea446689b9120d 0x19a425688f5082e 0x22c44668d8c920f) (w 0x14440aa83b51756 0x15924dcc4f513aa 0x636305818d0666 0x146a0bdcbfb02f5)) (q (w 0x362c49683338212 0x182e25686690d32 0x1dfa4fcc3b50ab5 0xddc1684a09814a) (w 0x1f742b887e6942f 0x31fc6994a2d8fda 0x23d421081271b1a 0x2892093c4ad0cd2)))))) (q (q (q (q (q (w 0x73c42a892109de 0x1efc35f8b210ba6 0x19f4561882d0d32 0x1efe27a8c18839f) (w 0x2712106c28f0419 0xa3e3ee88a10c6a 0x12361e7848d0a15 0x10ec08684191669)) (q (w 0x361c282482d9922 0x1c6c0a484d5055e 0x1a643d886690886 0xabe3f987d70cfa) (w 0x248429285871a69 0x2b1433e82151b56 0x1fcc3eb82af0d32 0x85633484430f62))) (q (q (w 0x31944e284bb1209 0x343a157c6690202 0x149628f8a8b151e 0x85610a82af1869) (w 0x110c38d867d1035 0x8543f142af8f8a 0x3b40c08d7c842b 0x27dc4f2829d0fae)) (q (w 0x26dc3f387dd0d9e 0x2ce43458443119e 0x884149893f05e6 0x184c334802b0d4a) (w 0x2c9c32a8bd70a4e 0x8cc21f418191fe 0x267a119c66913c2 0x18b22c3c5270c26)))) (q (q (q (w 0x181416081f5184e 0x8cc3c988fb029e 0x1ec43ea80e9041a 0x2c9c34d86550b9a) (w 0x161c26988ff04de 0x8546d0802b0302 0x8dc3c941818fc6 0x101c6248356842b)) (q (w 0xe44119ca5d0106 0x1a6445c87dd105e 0x1fb43f989450892 0x14241e182c10cd2) (w 0x1b6433e87d6846f 0x1fcc11b86990992 0x35aa11bc2bd053a 0x8da2c3c3cb08fa))) (q (q (w 0x36840a4818104de 0x1864626873e846f 0x2a8c3f682c110de 0x2a5c5b3850918ae) (w 0x9bc11b814909a6 0x368435f42378302 0x186633486058d32 0x8b4207804b12ad)) (q (w 0x6cc3d98ce91206 0x1f5c4d2818b0362 0x274414e85e50fce 0x1a2c34e86cf0d96) (w 0x1afc34b874d0cae 0x251423b87ff1546 0x1f64282850918ae 0x62e54c87e90f62))))) (q (q (q (q (w 0x62c09f814f0429 0x1fb430c87f3136e 0x8dc59786690886 0x101c62c41b38302) (w 0x11dc49886be842b 0x1f7417986690a0a 0x1fb2116c4d3128a 0xc9c0ed42378302)) (q (w 0x8cc148852106ae 0xbcc5d18c910106 0x14243ee84770786 0x112426a89450a0a) (w 0x8dc13781b30582 0x3a41b142338292 0x19a430287f281d3 0x19a40c543638466))) (q (q (w 0x1e4a0c5c14909a6 0x8b409f814f01d2 0x62c3968b3f0fce 0x6cc119823706c6) (w 0x1422074c7e30302 0x1f6462b85050b0e 0x7f426a814f0fd2 0x9f43e882bd03f2)) (q (w 0x1b843f6814f0faa 0x1fcc48884ff01d2 0x5b44e48c808303 0xaf40ea8a7d19d2) (w 0xf7a0c5c27d0fa2 0xaf42bc8ce903f6 0x243c13e818b0582 0x14243098aa30e7e)))) (q (q (q (w 0x13343798a9918ae 0x1a940c086c709a6 0x1f6427f80e90d0a 0x6060a787e50fd2) (w 0x62e63186931389 0x315c28285091546 0x1fa43ec802b0d4a 0x3a437089b70fe6)) (q (w 0x6040a4844309fe 0x20b407684408367 0x13543d889450fba 0x1f5413781490fda) (w 0x3840a98ac7011a 0x1dfc0c087930976 0x1a143798699182a 0x1fb433484ff01d2))) (q (q (w 0x244a046c1b3165e 0x12720c0c41101de 0x85441641b398c2 0x2a5c44a42158876) (w 0x8560a98214845b 0x18aa119c4d308c1 0xa4c6c08d050bca 0x8de2e6857f0a46)) (q (w 0xd8e36581df0be9 0x326a208c6351156 0x110622284470096 0x10e224ec58306bd) (w 0x1dbc20844bb81c2 0xf9c0ed44118e7e 0x2f5c3f643f387e6 0x328c64386d08b0f)))))))))) (q (q (q (q (q (w 0x1dbc3f9828f054e 0xf142c3822d0e7e 0x2d0c4a2847708fa 0x12345e684d50a9a) (w 0x18e42ab844a851f 0x232246c8a10622 0x11f4282428f851e 0xa3c3ee45578996)) (q (w 0x1de41ee875e851f 0xc241ab808300e6 0x101c5b984450b26 0xf0c6488b4f1736) (w 0xbcc282850908ee 0x359407445879746 0x13542c345f589fe 0x234334828f0b0f))) (q (q (w 0x1f9c4888236851f 0x318c20788a10fe6 0x19a401586a5078a 0x1bcc1478bcd011a) (w 0x315c27f80e90d0a 0xf0c2828477045a 0x26dc2fa87dd0a12 0x13544d684430bea)) (q (w 0x52404686690b0e 0x3a606588c0811b 0x207211bc40f0821 0xa3e5cb871b0cfa) (w 0x8b407481810e85 0x1f1c1474411910e 0xa742c08411172e 0x9f43e882bd03aa)))) (q (q (q (w 0x88427f84430aae 0x104628483c518ae 0x103c38b87451849 0xa3a246c8a1091a) (w 0x19a422186991542 0x234189828f89fe 0x1edc51b87c68b03 0x12342c081690fa6)) (q (w 0x23401586a50822 0x11dc2848221179a 0x1b8418944118a0a 0x243c0a4808d0822) (w 0x252453c82808823 0x133439f8a971066 0x315c2308a97179a 0x14242828c570316))) (q (q (w 0x62e54b8bcd08c2 0xac35284110292 0x206c40f85248503 0x221c37082ae8823) (w 0x92c20842af89fe 0x2e5c4444411979a 0x29fc2994461912a 0x3bc0788639040e)) (q (w 0x31ac1cf844b088a 0x29f4157841108c2 0x23401586a5053e 0x14241108613179a) (w 0x1f440ea855718ae 0xa0413e82bd053a 0x2afc0b782e681df 0x147c54787011506))))) (q (q (q (w 0x1b84210892081e3 0x1f1440d8887055e 0x1d5439880f0855f 0x20e2078cc250ea2) (w 0xc241258813010e 0x1a94078840f088a 0x14145e6808d0056 0x3c628483c318ae)) (q (w 0x1edc41486e1051d 0x23415780f10496 0x141423b82210502 0x3be487814901de) (w 0x3bc01586a50315 0x92c41140ef8292 0x2340c5c94501e3 0x20ec481428181de))) (q (q (w 0xa7c07883cb03fa 0x9f43e882bd03aa 0x315c2ab890f179a 0xa3e04680ef0a12) (w 0x1e9442582150f19 0x54c3c042158f92 0x21c086824b122a 0x103c22380ed06b2)) (q (w 0x11dc5e682150366 0x8540708914842b 0x142407883cb07ba 0xa04147850518ae) (w 0x234334802b0d4a 0x77c14901de 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,3136216737647807332357),(21,16979255381),(25,66800826099900788803485832),(28,8560320698775479427205),(29,604184865318429938479321612437),(34,161631296610313),(44,13825794191),(49,76776124638478873618284631),(54,6980034645),(60,923348437818286213),(63,76171182104311845520310405),(70,9335011860384760733783),(72,544759511306622050728527675525),(73,108313439240333),(79,3837341644433029382212),(90,7342691439533838475398),(94,1080956828496298056),(95,100067639189659),(96,117661972979867),(99,119860593524918),(102,631425893117043759520488333460),(105,1918587496001439842308),(116,3837377671029682577413),(117,959366236432547868),(119,626466576508978421098210902103),(120,16107511920),(121,100616589467780),(123,9372085527155850346583),(127,968391031162069127),(128,92369446756405),(131,8560194581488607092818),(135,262466865186185465618499870747),(136,5030607103040759198264794079887496),(137,42540427911502140677686509819114012759),(138,9224371956933029240979),(142,66498963579883003948712076),(145,102265387180181),(147,348491518001465399547181123792765132742805),(148,1035950524204638342),(154,5192928284428645734132113135296674),(158,77078356138405333248000157),(163,85771571437601),(166,436899746758762513),(174,247607957346947703477347958790),(175,161631296610310),(176,222108194734179),(179,75566940622994009411387555),(184,1315079681447600132),(185,1315106069726666756),(189,1080990367828877417),(191,810742502202318980),(192,14647138180724012105732),(193,1751951388109856789),(197,8855198317050233167904),(198,9076838540037728886919),(200,819750800968704134),(201,1035927981531652230),(209,1769972931565568044),(213,2854842513474000280329566383196065650500247714),(216,102266259734690),(217,2515281262251981731506388558430236),(227,73752924623199418436657316),(229,9335137998565105508516),(231,5192928284428424359695179926921300),(237,119860593524904),(241,860289795288826018),(242,594274089346039146732810502280),(257,837766848812695697),(259,262473816140686350512724017158),(262,77380587593326032837787810),(271,1035953272043544681),(278,17046528094),(281,572010484829118496),(283,21103766325435267874715955156608450626),(285,1098999269653364883),(289,105014636109975),(294,249),(297,2039860),(300,262470492295739760873408970758),(302,9408965510005369086174),(308,76775645023141753464930473),(312,12819243040),(316,68725651234845),(323,563000534513369133),(325,1139514621721690274),(328,139102919499972),(329,626471413245770012427306827944),(331,1135011022027194523),(332,138551150149788),(333,68727664902197),(342,631423777755100320911433457798),(345,17047216310),(346,905315893877219460),(353,80273342496835),(355,6308945987),(356,1004420378071195782),(358,887298196832829572),(359,896305396087570564),(360,950348591616016516),(361,124804368744580),(364,4612154448320548937801),(367,5111761501465224958596606862622853),(369,3837377684775725842509),(372,563000536124137532),(373,11953940565911115702276),(384,1026937276964864197),(385,954875284611965060),(386,1026932878649892996),(387,71637415128354257066598598),(390,508963389319012425),(393,17047036030),(395,508966138500882449),(397,2080894),(398,12027664488512367419431),(399,1139532216055480488),(400,12027736550504854511622),(408,122060220784775),(409,1153045214430625941),(411,963883583378350214),(412,1035941177416278150),(413,1035945575865442438),(415,10773348928149528936452),(428,13423157320),(433,906210496653181138927253831743),(435,15053020595190753755202),(437,923326993851793540),(439,932334193106534532),(441,77078319244940828349309135),(442,986377388634980484),(443,119860593524899),(446,9335097462319832473769),(465,2251609936497483573855380341899308),(468,572024230469156911),(470,572019280922140745),(471,1098999269787607236),(473,1085495069048594558),(495,2271892346101135253292025345753104),(496,74357830281905344559308966),(505,981899631222128785),(521,13503584177088541343790),(528,9445881522747256512685),(540,120960574849172),(544,2150187986168168849249794175631432),(548,92368641335345),(553,122060220711062),(556,1013428127551529110),(557,1148538315932745878),(582,20605143560309037084768637425786888220),(588,2150173130585465956269840052797468),(589,9076653868810755031091),(590,8523427200731180466312),(605,120960574849181),(608,1135030266232471708),(611,515044718053547161499015979150),(623,12282298420),(637,124809201172684),(656,92368775725188),(663,4095650118955552137298),(671,77380587606836828095307837),(675,1062977070777794724),(678,6510313559),(680,1080990369707925609),(687,1071984270166769830),(689,468429892288651341),(710,74357719601440902302277839),(724,279808000370424893023302664236),(727,76473450434695851343683710),(728,9445818456959310102673),(729,1044949476249747589),(730,1148555905367113890),(739,13429734148748914294828),(740,13429788193594314162220),(741,13429788191944442740780),(751,1080994217999302828),(752,1135039063399170220),(753,1135037413527748780),(756,38387896282777701094899756),(760,314470321470415540720478142508),(763,887277852243435580),(764,9335097462319832735908),(772,9408924972111030116527),(773,77380661434356521475252437),(775,1080995317645164718),(776,1144046262788145326),(785,9335178533710396661980),(808,1071984270166614182),(816,75566055071188231870718099),(826,463922444504735795),(827,9187577559523157352663),(836,1153058410315161801),(842,69825297096763),(849,74357940935341591244529847),(859,8523301094991194112132),(864,1153060608667254972),(866,1148536116574019782),(877,1153061708313116862),(878,4686026999605779816518),(884,1842034377115516977),(887,9335137996365948010660),(891,3099179116718851145732),(892,436900846605959197),(893,1751958533056086060),(894,1787965337157812228),(895,563017031214735452),(896,14352044320389790793794),(897,1842008532686258180),(898,486445941139333188),(900,14315051718961883398148),(901,3350805),(902,1085491218744680517),(904,3219749),(905,3252517),(906,3350821),(908,8301940149613669564564),(910,14499618272979467206722),(911,2515281263158786803703400460992540),(912,1783483730447679532),(913,1819512527466643500),(914,1842030525603495980),(916,3350833),(917,80273342496875),(919,3252549),(921,18611402971251436539972530031500501053),(924,3252551),(925,3318087),(927,14942340130748496445506),(928,224307217989731),(929,14610298737421724516418),(931,3252585),(932,1080989265834221673),(933,1040453574143418569),(934,572019282331631663),(935,1026900988382969956),(937,981897982156275784),(939,954843394345042004),(941,1134987379439861884),(942,1143994578694602878),(943,1080944183911415920),(944,981902380337037398),(950,100065357119620),(953,1035908187637710950),(954,1008926177124515936),(955,810728206269186100),(958,9445872508950864896200),(961,9335137994716478775460),(968,314468809833471633322033012780),(972,1085494518890438791),(973,8892344073304957108406),(976,16644489384),(983,15089819494550180372486),(986,138554573168781),(988,138548934582325),(989,3837377668281373466660),(990,2150098844208105591415719610859524),(991,1148557008704381135),(993,1085493419378811013),(997,76775645023141754001875113),(998,8855473082259047522356),(999,1116972980930379896),(1000,29140279623709),(1005,8560329705973257527465),(1013,1040433780048076967),(1019,34156176262752335741722694),(1024,37783101313563761207640132),(1027,14905478176593488027680),(1028,9445881522748867313852),(1032,77380144857964065217847501),(1040,1031445275242373253),(1042,1384568),(1045,1148541615004549255),(1048,77380587588826834210037908),(1049,8523317280),(1050,4949482416688578056022604863799428),(1051,117109263868038),(1053,107),(1054,1085491218744918185),(1055,1040457422299799716),(1056,69822545395741),(1059,574474002033391393988452622470),(1066,981901280825409620),(1074,77077913371529712034717864),(1081,262470492037476332790507159556),(1085,8560329707623531487365),(1087,1139543211977121952),(1088,1026940575633997924),(1089,77380587606840682627981486),(1096,1080983771162443888),(1099,1144034165945630846),(1104,463922444504809545),(1105,1080990366620917865),(1106,69827377741886),(1107,51682885672982),(1108,563009333223923780),(1109,69825297276990),(1110,1000287592003346619396503273478),(1111,572024230469492798),(1112,1153061708313116883),(1113,77380661434359819607163062),(1114,51682885394454),(1115,14942340133497879494722),(1117,100066027610165),(1118,1148541614467727510),(1119,69827377725500),(1121,9002970490153102114949),(1122,126456656355462),(1123,5192923332063693573856379245240482),(1124,9445872512251077689564),(1125,495453140528439366),(1126,120960574963893),(1128,2271904730338006202848682145497134),(1129,9408979022454189686972),(1130,5132068673496107380244853863981089),(1131,4464621033075656753200),(1132,999917328266281095),(1133,54432134520902),(1134,3837377677628765970468),(1135,73753182891143743537709225),(1136,74357498236005668642955430),(1137,1040449725517078678),(1138,69827377872990),(1139,12819284141),(1140,7933005284632488460420),(1141,9003024534998502449353),(1142,47834460618772),(1143,69827377872958),(1144,1031448024156020871),(1145,9408852905719019782279),(1146,9408979022453115945148),(1147,990909029768831124),(1148,9445818456959310438560),(1149,1031444175731146949),(1150,92368976642100),(1151,9445872508951536042172),(1152,139104663273524),(1153,262470492037476332793191841836),(1155,9408979012007352770732),(1156,454892702778163205),(1157,572019281996005438),(1158,7674732831760427630725),(1159,52),(1160,1482920),(1162,1277980),(1163,1044947826982305928),(1164,2039976),(1165,9445872508950931939516),(1166,9445872508949925167261),(1167,959379434061930643),(1168,1148522920622260386),(1169,1076480171736342663),(1170,69825297342526),(1171,9335052421375286984858),(1172,9445872500154973159629),(1173,46733808001044),(1174,633902378470248623924932419732),(1175,9445746390018014355616),(1177,46732801359901),(1178,572025878662783005),(1179,959379434061930644),(1180,4686022496006420889647),(1181,69827377725493),(1182,62126433763345),(1184,74357940935341590908985522),(1185,45633759518740),(1186,508960090515644448),(1187,68727664771125),(1188,8523218976),(1189,9445881522749001547998),(1190,32039670540121858879045636),(1191,17047142463),(1192,623995533130310267332200071364),(1193,262473514794756239832910438404),(1194,37783101313563761207377956),(1196,563003285440184340),(1197,53332488618001),(1198,76473561146694288360972489),(1199,8560320698775009263749),(1200,1139514621251829917),(1201,117112082825397),(1202,3984965149814021595204),(1203,75566866777478066511241399),(1204,69827377856604),(1205,76473634987712128990462130),(1206,77078356138405332241367197),(1207,53332018634781),(1208,1080989267109322861),(1209,68723033915412),(1210,5192923329040788656934808920064126),(1211,9445818464106941382829),(1212,633901471333153050184327495884),(1213,77380661420846272550281435),(1214,9445881522749001547966),(1215,68723033899040),(1216,11878760480),(1217,62128917299217),(1218,633902378470253125874822340789),(1219,572025878663045173),(1220,1139536611148849264),(1221,1026930678417760325),(1222,563017029469773901),(1223,563009331076177940),(1224,67623992074260),(1225,8855450557666524831773),(1226,9408965512754617892927),(1227,309519165997544756919495245870),(1228,68725651431484),(1229,563000536661000252),(1230,4169419070955336572998),(1232,69825297104947),(1233,436895898602676292),(1235,572025879736918108),(1236,47834460635158),(1237,819740900598718549),(1239,8855256863845388984352),(1240,463926292795432998),(1241,563000534983155732),(1242,554003234286264358),(1244,633902377437140875557440299180),(1245,633902378470248623925267964085),(1246,1108007568553975958),(1247,9076897086833086128283),(1248,563017031214342189),(1249,9003056068993060806820),(1250,8523825239),(1251,572025877857533981),(1253,562997787881611284),(1254,9445818464106941358256),(1255,4058752127208035762198),(1256,572024230469492830),(1257,562996688168853533),(1258,1153045214430617760),(1259,9076811512392852299974),(1260,1108009218089869510),(1261,1108003719121903763),(1262,118210789040275),(1263,1013431426018943123),(1265,66497856833789775383339156),(1267,9445818456959444811981),(1268,8781695141208258961583),(1269,21103786607845476247582132495257681956),(1270,50583374045252),(1271,9445818456958974943392),(1272,563017031214735420),(1273,117111142907997),(1274,626465669814951511987508527236),(1275,463922444504735766),(1276,74357498236005668240351430),(1277,9445872513900143747260),(1278,9076843046387410083975),(1279,70125113953013925757911172),(1280,41211057936378048911392574108870181030),(1281,9187577554574884798590),(1282,9408879935013365555335),(1283,4169432575156343152648),(1284,62870636630557474967060496),(1285,1013430327111630998),(1286,1148541614467629206),(1287,8560329696077853819015),(1288,4686017992406793510960),(1289,9408965512753543241791),(1290,4464621031974131597329),(1291,65894242622850078675615876),(1292,1080989267109290089),(1293,8523849815),(1294,9371972920119112179817),(1295,1139534415078768788),(1296,9076870068535266418886),(1297,138550680191037),(1298,633902378211998707192077582498),(1299,9445881521099733975103),(1300,1026930674324349033),(1301,1026930678418055273),(1302,1080990367829262441),(1303,9445818456959444811983),(1304,1148550411231920335),(1305,77078356133923176916361426),(1306,9298185943824139755625),(1309,37783101295547713162223652),(1310,4169432588350818648072),(1311,382843355748802580),(1312,9445881522749001416894),(1313,69825498669118),(1314,123314603042287727034376258),(1315,1130538760830238870),(1316,53332488708128),(1317,307042076661112988414421516332),(1318,53332421550148),(1319,9445881522747390746814),(1320,53332421550112),(1321,1080994217999442092),(1323,74356870952089782995337278),(1324,7674777890300112208007),(1325,1148536116574019785),(1326,1139527817807634633),(1327,572019281996062790),(1328,563003286044188704),(1329,62871559003799854209179781),(1330,508960089911697440),(1331,16912310332),(1332,572025879736918076),(1334,544758000333995134207485255828),(1335,8389484636),(1336,8389361723),(1337,9408965508355497582782),(1338,69827176046639),(1339,2064508),(1340,69825296998447),(1341,307042983687519092713074475052),(1344,9408979023553701462238),(1345,58830852235300),(1346,68725651120160),(1347,59243416400319521383055493),(1348,3837386693622704234528),(1350,1835104),(1351,3837386691975785865248),(1352,77380661380308928101482672),(1353,486445941273698372),(1354,468429892825489444),(1356,8523595835),(1357,572025877991931983),(1358,1071983720276877513),(1359,9408924972110828986569),(1362,563007134804353069),(1363,37782953708079925550268453),(1364,4612172464368527114300),(1365,108312969494662),(1366,8389091360),(1367,1148550411231879313),(1368,631425591586668718407550746814),(1369,1040449725718405270),(1370,968389382095954055),(1372,68725181653069),(1373,9408947493956987895931),(1374,385041),(1376,69826370846779),(1377,9408979023553701355727),(1380,15033770080),(1381,65894390187793823386845316),(1382,9335128966624020021405),(1383,2271899778577775274351287710793772),(1384,77078097884011393944461478),(1386,50583642480708),(1387,8560329699926614810760),(1390,68725987065885),(1391,1135007168165814357),(1392,37783101295547713162223684),(1393,1031445275377049801),(1394,68727060406304),(1395,70126110207819738898301060),(1396,609136625549358428175966994566),(1397,70126110207823587592184006),(1398,633902378359595187678180262094),(1399,633902378470248625024578281678),(1400,7674750867053080666247),(1401,572025879736934462),(1402,8523395679379461947524),(1404,9445881522748665798861),(1406,8523726945),(1407,3837359659931050475552),(1408,1842000837849948164),(1409,3837386682078973206596),(1410,68726255427661),(1411,11216124826914795069456),(1412,68725651497020),(1413,468430992672694351),(1414,53331683303456),(1415,140202431144134),(1416,88255422209552704338296836),(1417,1076486768202145926),(1418,122608969900183),(1419,53332622876701),(1420,553999385324347465),(1421,9445746397715132653728),(1422,572025879736934494),(1423,77380661434355418205061282),(1425,122601385640006),(1426,1139534415078654100),(1427,9445872513900143747292),(1428,4612194982366663966773),(1429,1067410293070250052),(1430,1108007568553951415),(1431,1080989266169765993),(1432,896308694622478468),(1433,69826572509278),(1434,7785431311700773118084),(1435,1260136400224025753728053108804600303204999200),(1436,1035937876733272169),(1437,1080990365681393769),(1438,53332488675408),(1439,1080973873006977129),(1440,92369514045574),(1441,6510272592),(1442,9003074085041173471396),(1443,1108003720128938134),(1444,572019281391935567),(1445,307042983687519092713074475045),(1446,3837377684775725768740),(1449,9445872506202488479932),(1450,77380144848956865694474416),(1451,508966138433806372),(1452,9445818456959444656288),(1453,1098999269653364869),(1454,9445818456959444811977),(1455,990909029500035205),(1456,9076883578784056991945),(1457,9408884439714182586569),(1458,9445881521099398504670),(1460,1013431976714305617),(1461,8302025743298712903840),(1462,9445881516150522241214),(1463,8449545644995674964101),(1464,1040449725517054102),(1465,70126147096801536703266948),(1466,1031441426750709908),(1468,1098995421161300116),(1469,1148544913002610895),(1470,6510329948),(1471,1076417492459208774),(1472,1013427027905642644),(1473,1108007568553951367),(1474,1108003719927357575),(1475,1153045214564941981),(1476,73753182900152593737752777),(1477,81917643235378),(1478,1139528917520589001),(1479,139102651064477),(1480,8560329692229227577479),(1481,138003609215111),(1482,8302034753246612496544),(1483,1148557009375518910),(1484,1031445275242733716),(1485,1031445275242733749),(1486,1098999269652856979),(1487,32988570296337),(1488,77380144857966262831538351),(1489,125908377215123),(1490,9003051565391419875492),(1491,1139534415481462938),(1494,1044949476249747625),(1496,936859236700815493),(1497,8781695141207319584934),(1498,508967238012313617),(1499,1108007568822427783),(1500,127008023060627),(1501,1062977070777794597),(1503,53330475188253),(1504,7933032307332180639879),(1506,609136020754357694537387278470),(1507,6510067772),(1508,563017029805056045),(1509,1108007568822427798),(1510,67),(1511,8892375602350102446216),(1513,9335137994716412084412),(1514,7932955736241568268438),(1515,1148557009375502556),(1516,1139534415078768836),(1517,1148557009039925461),(1518,9445872506202152755387),(1519,122060220833975),(1520,8523259933),(1521,954878033323925636),(1522,86321663098964),(1523,9408979023553500029150),(1525,9408911461862038323398),(1526,15053034108739421585474),(1528,604186074354943536044875022504),(1529,1040457421293019305),(1530,17614238560735380151456110419145769004),(1531,563003285440069692),(1532,1013429776953188487),(1534,633901773896676362166604251298),(1535,53332622778385),(1536,122060220711095),(1538,131957436235919),(1539,122060220588179),(1540,1108003719927611575),(1541,4161241117),(1542,8389115933),(1543,1148541614467629239),(1544,68723637747741),(1545,1031445275242807497),(1546,76473782561602588541460497),(1547,4021858626415561875526),(1550,995412079304810661),(1551,905316444572663956),(1553,1085493418036633764),(1555,114905475432480),(1556,495452590638293065),(1557,29139474292756),(1558,954875284611965093),(1559,9335137996365679403184),(1560,463918595878494230),(1561,1139534415213011092),(1562,1376308),(1563,4058752127208774099017),(1564,68725181423645),(1566,1080989268317249641),(1567,508963937866604583),(1568,68726724927508),(1569,20605326119329653072614739004164243522),(1570,4686022496006420889679),(1571,122060220211335),(1573,1040455223679312073),(1574,69826371084375),(1576,4464566973385440542788),(1577,1013429776952729733),(1578,633901773896676373163666931885),(1579,53332622811168),(1582,1035953270835585129),(1583,16912818300),(1587,1044962118283944007),(1588,77380661420849020725223623),(1589,152464114477142015958780081212700852887598),(1591,4685981958111746515017),(1592,3910970977696532979718),(1594,8154384229017440518280),(1595,73752334255336415106220165),(1596,8744747577974843482260),(1597,572004986935435337),(1598,8892362091551220351172),(1601,1918587497101152796676),(1602,119687567288493311217205314),(1604,8302016732800721682577),(1605,77078245444448234050519202),(1606,1112516666678870180),(1607,68725987065941),(1608,120960574890117),(1609,8117526773515532419205),(1610,1071983720276615337),(1611,1148550411634647206),(1612,9076870068535266394247),(1614,2576175541549621358745259415650348),(1615,21103786620225480697436294949256937516),(1617,8523218973),(1618,60150036978055297937506438),(1619,1139534415213011077),(1620,62128917299273),(1621,121501739794500),(1622,77682782186277738173423831),(1623,3394583752918373408805),(1624,468429893160902701),(1625,68723637919792),(1627,1842030525804879918),(1628,1044949476249747601),(1629,74357424408490929508958408),(1630,77077913403062607148753104),(1631,68726725238869),(1632,1652879341253935148),(1633,90713736257586),(1634,9335083938325132976273),(1635,69827377856572),(1636,604184865318429859854844076052),(1637,279807395833728110513388732462),(1638,454910297112125460),(1639,277331515939669825596911108140),(1640,8523726907),(1641,8302034753246343725201),(1642,68726725271643),(1643,68726724976693),(1644,2150158270771006118243477641109550),(1645,14647012043646870560774),(1646,62126568210477),(1647,108307734503444),(1648,436895898468458528),(1649,2292174755704676234238832788545585),(1650,4612235519711716900941),(1651,468426593351049284),(1653,38387564232378275183771710),(1654,572019281995743291),(1655,2535563671855448907461402672087084),(1656,468430992672546863),(1657,17614238560735380151424580822902341649),(1658,2150175605558518084890695901216785),(1659,119989023840511190087385094),(1660,508963938873499696),(1661,9408979023552627589310),(1663,68725584339004),(1664,9445818456959310471328),(1665,123156577378391),(1666,626471413061253009550160543838),(1668,8892371098750475092164),(1670,1076422440328437777),(1671,17614319690372888063741565640496234533),(1672,7181320242),(1673,9408924972109151125670),(1674,62128917037073),(1675,9371756723147742289941),(1676,69826572509271),(1677,572019281391763503),(1678,495453140528185395),(1679,1148550411634647238),(1680,262474119626695511910847709250),(1683,9408695262138332397718),(1684,119688268305299409180672066),(1685,217710416355372),(1686,98967322140813),(1687,604186074244249544311061151885),(1688,47834259333127),(1691,77078356138431724748464290),(1692,8892235975917911220360),(1694,1157564204669861984),(1695,9003096605238333579460),(1697,3209967671400791711748),(1699,1035947774888738918),(1700,1085491218744901801),(1701,9003096601389706879145),(1702,1085493417432424617),(1703,74357498236005667501695111),(1704,8855464099249048592480),(1705,68726725247029),(1707,67623992074276),(1709,92369446740029),(1710,468430992873914404),(1711,563000534983155748),(1712,37782953708079374922121269),(1713,1040457421158785193),(1715,631419546256495266526410383522),(1719,981897982155915292),(1720,123705862881296),(1721,9003051565391755419781),(1722,1035953269896061033),(1724,9039904516195933970589),(1727,604186074354943536045479067816),(1732,307042076661112990063823175724),(1733,633901773896676373164203933905),(1736,38387564205351728073662512),(1739,1376376),(1740,1013431976714641553),(1741,120),(1742,4169459613796068098093),(1743,1013429776953188485),(1745,720658413684662405),(1746,819740899793084437),(1747,819754098697609237),(1748,8486313007608073199637),(1751,1026930677478531177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506472,get4 s2506472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c1a10ac24f0f29 0x32c15e822f03aa 0x243c0c0827d0fa2 0x8b41b387430e52) (w 0xf6423b847d17ae 0x14242828c57078a 0x3bc0a78613179a 0xa040a7818a8503)) (q (w 0x26043154281811a 0x31342f485e504f6 0x8b40d984630626 0x123423b890f17ae) (w 0x141462b83c3078a 0x2f3401586a50a12 0x52430985cd0b2a 0x6ce14080ef011a))) (q (q (w 0x2340d981490315 0x6ce2cc835e8317 0x2f605e884d05e6 0x6ce17980870365) (w 0x62c28483c306b2 0x3be0a4808d01de 0xd241a2801f05d5 0x62c3978c848317)) (q (w 0xa3e32c895c8503 0x2f2077c4d501dd 0x15bc2a78551184e 0x1adc1ad40bd8ae6) (w 0x21ec0438ba305e6 0xb9e2bd8850855f 0x141423b8bd718b9 0xd6607784d50a9e)))) (q (q (q (w 0x2341ac84d50179 0x309c31740bd81de 0xa7426482bf03ea 0x20742fd8b9716ca) (w 0x1a6407785670dc2 0xb3420c823a86b3 0x32441ae835f065a 0x159c61e8749010e)) (q (w 0x10462bd881287b3 0xf640d9844b9046 0x142428283c308ee 0xf66077808d0cd2) (w 0x11861c583870a85 0xabe41f8163055d 0xf6640e84d507b1 0x317205ec0bd06b2))) (q (q (w 0x6cc40943598a9e 0x11f604685090786 0xd6423e84d31051 0xd6605e80ef0ae6) (w 0x31c3b684170475 0x3244176832d064a 0xf0c23b835f06ba 0x134c04385090a0a)) (q (w 0x19a440e88291456 0x2f40778567011a 0x8dc222423b86b2 0x8cc2848c570686) (w 0x207c414881309a6 0x23411d881d055e 0x2f440780ef0ace 0xd641ec861306b2))))) (q (q (q (q (w 0xa3c52e40bd8292 0xd6c1d8833b0026 0x19a404381b30522 0x15bc3d340ef85e6) (w 0xb9c44d42338f46 0x2f4125808c846f 0x2f600682d0811b 0x8ee447857310a1)) (q (w 0xa3e40185730ff1 0x1fca173c9210f95 0x4041a1c97511ea 0x55437684ad0cd2) (w 0x2343f187d510fe 0xd6604687e28203 0xf664e284e71631 0x1f9c3ee847d8fe6))) (q (q (w 0x1f5c08086ed130a 0x19a41a1410186b2 0x20ca1a1c6ed095a 0xd0c09f848d8a7e) (w 0x12b437688f90cd2 0x1f5c1ac81010492 0x17942108b1e8203 0x1f946378c290fe6)) (q (w 0x12b43d887dd0fda 0x76a1a1c3590202 0x10842ec89b9120e 0x12b43348bdb11ea) (w 0xd641a187dd08fa 0x187c1bf871c8687 0x57c0fe87171422 0x22bc15082a518e2)))) (q (q (q (w 0x156462686330092 0xeb42f38c37139e 0x1f643f487ed0fe6 0x56428940498622) (w 0x1b8c59f804882bf 0xd6408083430fba 0x49c28d40498fce 0x24b44dd8d8b0c9e)) (q (w 0x19a434c86e31466 0x34643f94127895a 0x2343f187ed024e 0xa7448542a18202) (w 0x132437182450fe6 0x146c02f80610fae 0x1cc4c983570a26 0x19741688bf90f26))) (q (q (w 0xa4425d87d50c9e 0xbcc5cd8c131746 0x1fb43d88c910542 0x2343f184ad0202) (w 0x1541aa40498092 0x1243f3405586be 0x4061ec88448093 0x2b22148c27d1815)) (q (w 0x44a150c049011a 0x59a089c6ed0b5e 0x1f4c34c8af90cfa 0x19a42d781130f6e) (w 0x19a424641678dda 0x21fc09f86ed095a 0x59e150804902ce 0xa8402481270625)))))) (q (q (q (q (q (w 0x3464078412782ce 0xd0e0fe8a1081e3 0x1240b380f1024d 0xf941f8800c824f) (w 0xeb60ab8cd282cf 0x262425688c70c45 0x166407743d98c26 0x241c47d8b248843)) (q (w 0x19a447a86e31372 0x11f65ed85db095a 0x4c47d837713e9 0x26e448380d901c6) (w 0x19a447a86e308fa 0x2f6c2ed85d9095a 0x124093831308fb 0x108408042a18542))) (q (q (w 0x49c024808d0886 0x1bb41ec41018542 0xf6407882a087b3 0x3c602481270202) (w 0x2072080c6e30c15 0x12607880490496 0x156c2ae8061066d 0x234564835881e3)) (q (w 0x1b8c3638974824f 0x49c256866911ea 0x362c19988308543 0x18c34c86e30542) (w 0x124256808d0cd2 0x1df41bb42a1824e 0x1b8c3df8af90226 0x49c02486c70202)))) (q (q (q (w 0xcce024808d01ee 0x1b1c08083b30225 0x163c07b81270092 0xa84024808d0666) (w 0x832080c91101ef 0x3da089c1af035a 0x35fa07bc101049e 0x2b437b41018d72)) (q (w 0x1b0c2a08234841b 0x23423e8062846b 0xa2a031c0f70092 0x8d43d882cd031a) (w 0x106420b82ff11f6 0x2c9432786550cba 0x148c33480e5119a 0x18c02480f7095a))) (q (q (w 0x18c0934049824e 0x2360f3819c80c7 0x126024824f00c5 0xa2031c92513d5) (w 0xb84065808900d2 0xb74570402982de 0x3ec47140e58aee 0x49e279845081ef)) (q (w 0x11420c6c4870d5d 0xa6c40241e7882a 0xa2e2fe8a20846b 0xb32150c64708a1) (w 0x250c21542e18b66 0xd662db829a8667 0x1d0c69484830ded 0x1fca1d9cbcd0dfa))))) (q (q (q (q (w 0xe0c2e343d9917e 0x2c2c1d088da8843 0x156c030819088fb 0x19344a8448d8aba) (w 0x1b8c57744cd8c82 0x994092811889a7 0x48c01f41258172 0xb3c0d481d1039a)) (q (w 0x2e0c2ef834d06a2 0x1b04320866708a2 0x48e05c81250d7e 0xdb41b8877d0805) (w 0xfe46098d8a839b 0x105c250869b039a 0xb742b68a92839b 0x73633481cc8a4b))) (q (q (w 0x2e409181af0231 0x152411882948247 0x1afc6c58c5504ca 0x1904326834d069e) (w 0x2e9c091845508a6 0xfe434d836d0836 0x128428a81550a22 0xa5412787e08247)) (q (w 0x1afc62a8265035f 0x42c1ad42318c82 0x148c29d853d0676 0xdc435d8d8b0cbe) (w 0x1f443fe410b8d36 0x42a1a7c02b0cd6 0xa5408c8217001e 0xdb435f8c5504ca)))) (q (q (q (w 0x8c41a784730d36 0x4fc250869b06da 0xfe401581550f3e 0x29044a4886c8217) (w 0x31540d7802b04c2 0x11d432786470d7e 0x48c43381ff0216 0x4fc34d836d02aa)) (q (w 0x14441fc802b0a2a 0x48c3c4410b8942 0x128428883fb0216 0x3c19c410b8056) (w 0x994092811908a6 0x4965c183388247 0x48c35f86411975 0x20cc45d87f48247))) (q (q (w 0x3ec08c81131052 0x19fc5b28bcb0172 0x4fc20d8ba70246 0x14540ac840302aa) (w 0x128434d83710a22 0x28fa089c10b06da 0x218208cc0cf04fa 0x188c42f8b651526)) (q (w 0x6be33586bb0b6e 0x9bc0d7883310d9 0x4643fe866b0d7e 0x1e7c42f857905ba) (w 0x100c31181131086 0xdb41b8815502b2 0x145409f85110d36 0x44e085802b0942))))))) (q (q (q (q (q (q (w 0x6be43482550fc1 0x19fc10bc1051795 0x6bc20d8ba70246 0xac08981550216) (w 0x128428a869b06e2 0xa44513885a8217 0x44e320890117c2 0x216c5f082490ff5)) (q (w 0x1e740898815039e 0x5540ac81cd0806 0x145434d836d06e2 0x44e08584a10a22) (w 0x1fea091c24f0fbd 0x7fc091879d0fa2 0x1e1c28a813f02aa 0xfe41fd81cd10ae))) (q (q (w 0x42c25085110226 0x44e02487de8217 0x48e024802b0ead 0x2a4a0e6c32308a1) (w 0xee431641cf85ba 0x99601587e08463 0xea20e6c4f10399 0x13c458d42958556)) (q (w 0xb345658d08869f 0x5c00688911a8e 0x9943ef43a98026 0x11ce3418c0884cb) (w 0x14ee3b0802b10a9 0x19fc22886590ac9 0x14fe33d8be68a7b 0x15061d880130671)))) (q (q (q (w 0x23222abc3f703b5 0x13b4085456d8c82 0xa8632082a08b03 0x291a093c67b024d) (w 0xcbc5f545878c96 0xb2436d45af8c0e 0x1112164c6e71a3e 0x33ea2efc8e518ce)) (q (w 0x1bca2f4c67b09e6 0x17d636086c30d32 0x17f668f8061192d 0x192c32a868b14ad) (w 0x192432e8b788c0b 0x7dc0fc83de8c17 0x95612a852083ef 0x186659f82ef165d))) (q (q (w 0x192640b802b1029 0x172e39287690b95 0x1936348868f132d 0x5ac31b83590a8d) (w 0xd6613f822f0456 0xca40b281690ac1 0xb8232bc7c10cfe 0x19fc5dc8355170a)) (q (w 0x128c1bb42e18652 0x72e2e681ca8cd7 0x4400580150a41 0x1a5c125876c8d2f) (w 0x4600880150016 0x1482335c4b30cd5 0x4dc15e46978b0a 0x27e1c0809e826f))))) (q (q (q (q (w 0x144a1c0c4f30a7d 0x30043b6453f87ee 0x1aee12585208d6f 0x1ac237bc58f0a41) (w 0xb54298843908ee 0x1c6e5858b028a63 0x27ea35dc6bb0ed9 0x2e52394c6990dc2)) (q (w 0x32467b472d8966 0x1bf618a86fc8e63 0xce23a2c2890031 0x58c4e147498762) (w 0x16fc454416382d2 0xc742a9416985ae 0x1bdc32b431d8aaa 0x195e25784388aab))) (q (q (w 0x1ac237bc4f31379 0x127c1bb4751884e 0xb3c35b47558956 0x3ec3b646b78022) (w 0x19fc59987728edf 0x1adc264876f08ae 0x1ade00882d1059e 0x4416882cf1811)) (q (w 0x5a23b7c76d0cf6 0x1adc3ae41698922 0x19b421e46b78ede 0x156c0f686108edf) (w 0x1ce418e41ed8ac2 0x1de633884368e73 0x159c2ba89511101 0x19bc440477d8c26)))) (q (q (q (w 0x140a3bec5750efa 0x19b421b4787890e 0x1a3c24b85a88f1b 0x27c4358861b02da) (w 0xa242dc8b5719ae 0xf0c2c787730f2b 0x12ec1ab835b0032 0x1f3c3ad8575010e)) (q (w 0x1d3c21b86650cd2 0xb3c16682c30f1a 0xdbc1ba875305a2 0x1e36290801106d6) (w 0x1d3c3ad85b91aa5 0x1e3423b866d0cd2 0xd6c04284048f47 0x384261408586aa))) (q (q (w 0x2142cf87cf0246 0x1d8416782cd0c26 0xdbc1ba87530d6e 0x1e34290801106d6) (w 0x16643ca874e810b 0xd5c1ad83c30ace 0x12bc3ad8019010e 0xb0c21e808517b2)) (q (w 0x1d4c16882cf059a 0xdbc3d1878d0a42 0x216008837506d6 0x163c2cfc08706b5) (w 0xb3c16680850ee6 0xdac1b783750ea6 0x167a042c5210022 0xb3c166806d0ace)))))) (q (q (q (q (q (w 0xdd43a986b70ec2 0x1484008836b06de 0x1dda042c0850eae 0x10fa128c08504a2) (w 0x19c423b848f01d6 0x1b44b1875681d7 0x9443e781230efa 0x1d8416882cd05a6)) (q (w 0xdac1b783750d6e 0x148404287770022 0x152c0e489e2810b 0x89c554425198f2) (w 0x167e16e8ccd0a72 0x16920e3c1c1038d 0x1df62b2855b030e 0x1e362078cd50889))) (q (q (w 0x120c6b78be50871 0x1d143bb479588ee 0x1e8e21b8963095e 0x1dd41eb84cb0a05) (w 0x1abc440866d0f46 0xb3434787950dfe 0x15ec036875705a2 0x1adc3b081230eb6)) (q (w 0x441ba836b06de 0x132e04282550f9e 0x62c18886970ee5 0x321433689510e5e) (w 0x1aac28188810b7e 0x1cac16986130dfe 0x1b43ab82cd0586 0x1d84091875b0af6)))) (q (q (q (w 0xdd41b5836f0d6e 0xf5c12a87cf0022 0x1df43b64697810a 0x335c2f285a90ee6) (w 0x19b43a785b90c36 0x27045f2843f0c82 0x3ac24787771ade 0xf5c34b84770916)) (q (w 0xb3416182d30c26 0x1d5c19e82d1059e 0x48c3ad857b00da 0xdac1b786b70ec2) (w 0x9543e7801106ea 0x27c2075c4cb010a 0x3843a780190512 0x1d6c21b84390cda))) (q (q (w 0xb444b187770246 0x2142bd806d0eae 0x1adc3b082550f9e 0xb341ba836b06de) (w 0x1d1435742c38022 0x1ddc1618477095e 0xb34075877512c6 0x15ec036875705a2)) (q (w 0x1adc3b081230eb6 0x441ba836b06de 0x3ae04282550f9e 0x22043368cc30a95) (w 0xa2435885b70b72 0x1d5c16682d30032 0x48c3ad857b00da 0xdac1b786b70ec2))))) (q (q (q (q (w 0x9543e7801106ea 0x660758637010a 0x1d8404283d71679 0xdd41b5836f0d6e) (w 0x195c3ba42c38022 0xb3400c8be50586 0x2142bd806d0eae 0x1adc3b082550f9e)) (q (w 0x441ba836b06de 0x644b187768033 0x1b43ab82d1059a 0x9543e780850af6) (w 0xdac1b786b70ec2 0x27cc00cc01106ea 0x2142bd806d0eae 0x1adc3b082550f9e))) (q (q (w 0xb341ba836b06de 0x1de43bb8b8b0022 0x18dc00c84770d52 0x1d6c036875701d6) (w 0x9543e781230af6 0xb4435b8761010a 0xdd4166836f06d6 0x13c45c140198022)) (q (w 0x3ae2768b82810b 0x1a7c35081ab17d5 0x2d942fd858b0ca6 0x1b8c08541238dce) (w 0x6ae071843c8217 0x95628f8cf11511 0xb0e0158487113d 0x240a21fc8dd0851)))) (q (q (q (w 0x122c28544cb84aa 0xcbc1454697879e 0x1aa631b89f08517 0x115c23483b711f5) (w 0x1bfe33f841515ea 0xeee1dc83bb08a5 0x32395cd4f15d1 0x275a397c4b9094e)) (q (w 0x34023a2c67f065e 0x6e4160474f8956 0xa5c0984757837e 0xdec175412d825a) (w 0xbae1428b9e852f 0x34221bdc4ed1795 0xbd40d5475b8652 0x1dce253843a8357))) (q (q (w 0x10ea32bc0e10cad 0x376338841901ba 0x1c03e849d0675 0x19c63738a90893b) (w 0x1dd62e785950c61 0x130a22bc0f508ad 0x323bbc36906e2 0x2e023bccacb0646)) (q (w 0x12cc048477d85f2 0x37c086409186da 0x7ce0f9809a8f2b 0xbaa2d8c1590b61) (w 0x1ce439047a38892 0x28440da8b568e73 0xcd407f47a58b7a 0x16e42b48a9281ff)))))))) (q (q (q (q (q (q (q (w 0x30606089be8ad3 0x197a3d9c1451291 0x2cc05b845508e2 0x1bfc05d865e816f) (w 0x2dc21d843d08d6 0x148c33f866d082a 0x2ee33f828a816f 0x23ec145c5cf1a7d)) (q (w 0x2de00480b688e3 0x1bfe5878bb70671 0x7ca3dfc2a71149 0x19b418241f3877e) (w 0x10e421d838706a6 0x1f0626d8502860b 0x142a3e2c1490a15 0x1a0c59641438286))) (q (q (w 0x940258c828f8f 0xcda025c445114e 0x2cf219bcd1f0bfa 0x22c436247c98786) (w 0x33aa3e5c3b50762 0xf5c0a147cf8bce 0x1f4e0a485088287 0xc723eac02512a5)) (q (w 0x1cc1ab47f58bca 0x1360268c708ff7 0x2cd2269c4f309a5 0x19ec54047fd80fa) (w 0x200e30084f90fff 0x2ea402c2d71345 0xd8c36740bb8afe 0x1b2c1d3834486c7)))) (q (q (q (w 0xc82416c4d7078a 0xc861a2834b008e 0x135c417c3c50a05 0x20c626d894489af) (w 0x2df241cc33516e1 0x133c48148458992 0x6ee0dd85389097 0x2d621b80b508e9)) (q (w 0x2bb2426c1b7057d 0x1b8457c48558d3e 0x2ff40f8894a90af 0x144a434c6990db2) (w 0xf14586486f82ae 0x19a43708868910f 0x26e0f7809a9123 0x55400480df0121))) (q (q (w 0x148c2c2837c8013 0xdc1c983028123 0x16e43828ccc83df 0xe7c23e470585ba) (w 0x9840e181e2873f 0x19143208ad08387 0x157c58a824483c7 0x1a042c581870ca2)) (q (w 0x1946697839a88fb 0xd8c34a81df1981 0x1a3426e8c4d114a 0xa8c14f86fa8d2b) (w 0x107e20f8940912b 0x25aa00cc0190ebd 0x1243f0475f8836 0x22a659f87ee9137))))) (q (q (q (q (w 0x22e63f0806d0fbd 0x19421cdcd2d0735 0xe5c1cc8393071a 0xe6616e8964872f) (w 0x185c1d5845f11a1 0xaec36786cd03ae 0xa6c1c286a514ce 0x230613f88bf0d1a)) (q (w 0x231e06c80e306dd 0x232624f84ab03b5 0xd6a466c27f1551 0xb3c16680190b12) (w 0x236e1f8835e919f 0xdfc48148dd85da 0xb0415e86b103aa 0x72a47aca8514e2))) (q (q (w 0x72e2e68d3f183a 0x2fd237bc67b0ded 0x315c282850908f6 0x199c371886891f3) (w 0x2dfc36f4901896a 0x314a482c68b0c66 0x6e4356490786f6 0x305a485c2830576)) (q (w 0xdfe04f896906fe 0x42a43dc58510f5 0x199c4ae410b89de 0x191632288829223) (w 0x3aa157c599055d 0x107422b40eb8836 0x1dbe20a876e88af 0xa4a3e5c4f90f95)))) (q (q (q (w 0x4417342938cce 0x172e2d385ca85cf 0x402077c2af01dd 0xddc1d441018d6a) (w 0x5960b282e0855f 0x602170c2dd087d 0x17f41644181858e 0x31ac0d081f6858f)) (q (w 0x18e54180628343 0x22320fbca6f11e9 0x2212164c84f0ae6 0x20721bbc88d0ad6) (w 0x22321d4c8130ae6 0x337c1ac443f8ade 0x2eea1acc06d0ace 0x109c6a98d5f0b6e))) (q (q (w 0x4c22fec27f05aa 0x726696812d0392 0x1ad63da8c790259 0x1caa049c0930259) (w 0xd4c1a6810d13fe 0x13bc00b8018869b 0x144c3788b631056 0xbdc320834d0a36)) (q (w 0x1ad42a385450c32 0x17f421484770392 0x1e4c0aa8359018a 0x148c61a822113a6) (w 0x10245978b3b0fe2 0xac008806d0ace 0x183c36f434d8d0a 0x198400c8a0511ce)))))) (q (q (q (q (q (w 0xd4e0d286410c86 0x2d12307c8a300d9 0x286403f817506a6 0x145404986f10c1e) (w 0x11dc1f183fb0d6a 0x13242148bad122e 0x26a445382d50612 0x307c12580ed020e)) (q (w 0xac03685670812 0xd3412780870d0a 0x24e21f889880ff 0xcb43e6855106b2) (w 0x23b400c82d506b6 0x1fc06280d701be 0xac0368567049e 0x41a03fc34d010e))) (q (q (w 0x3142148c1f05aa 0x159c20489cb092a 0x202a083c34d00da 0xac10a8107049e) (w 0x2452083c07f069a 0xac0838c5f1872 0x243a03fc07f069a 0x1ee449e41079872)) (q (w 0x4fc3d382151ae2 0x41c62f421582aa 0xd34015807f042a 0x138c694882680ff) (w 0xb5440f8429088a 0xac41e8d490612 0x2f3410ac07f0812 0x184c2be87470496)))) (q (q (q (w 0x1b419e854f0a4e 0x13bc091434d80fe 0x233c19280171052 0x20f43e187990496) (w 0x1fc611834d010e 0x85441443258022 0x325a10acbcd0496 0xc9410a8671032a)) (q (w 0x15f43a383f90ace 0xcf4036807f0c26 0x18fa0cac54f0a4e 0x26a414e80ed0936) (w 0x856204868d11de 0x26342d582cb1a41 0x138c626868d042a 0x308a165c409088a))) (q (q (w 0x1fc2192c5cf0736 0x1f521a6c02b032a 0xd4e214842b14de 0xa2a11ac5a70469) (w 0x8b4220428b85de 0x153c19e822d89ce 0x2a6c346898d0d8e 0x6fc34a43598812)) (q (w 0xd641b28cff197e 0x184c204834d1536 0x2b521a6c54f00fe 0x11fc67f8cbf0e66) (w 0x347a1acc40906c2 0x5c009800d059e 0x2d8c3f94365912e 0x1fc036856706ca))))) (q (q (q (q (w 0xd3400881950a46 0x15740f0848c8737 0x274c3d6443f8c56 0x10fc2fd889f101a) (w 0x190433783250966 0xe6c17785cf0516 0x1b42b384090056 0x654291807f07f2)) (q (w 0x345c215428b869a 0xe6c2fd8cbc8737 0x173c19284770966 0x1a045b0836505de) (w 0x159c204828b0492 0x148c03f83f900da 0x9261a68011032a 0xa2e373869f12f5))) (q (q (w 0x6541a682490fe6 0x286c413419580fe 0x266a124c8290056 0x55416a84771446) (w 0x1f5c5ac8d490a22 0x92437384ef104e 0x92603f83f90056 0xafc09f8cab0a2d)) (q (w 0x7d40e0854705aa 0xa7449085d116aa 0x1a7c27786d90022 0xfe42b386e70cfa) (w 0xc9612582488383 0xc941a6ca1b0fe5 0x92453b84090382 0x706036802b00fe)))) (q (q (q (w 0x2892124c52f11c9 0xac53b43259242 0xc9633e83248737 0x28c2220c0111241) (w 0xbbc21481db08ee 0x20f463e87f305aa 0x102422282490612 0x1b41cd81c100fe)) (q (w 0x55427387ac8383 0x125428885130dce 0xe6c03f83f908ee 0xa146a142498992) (w 0xe741a983830d62 0x1cc2fe89a90676 0x9463e8bcf0612 0x924215842905aa))) (q (q (w 0x102422183590382 0x1fc309833d0ace 0x1b41cd81950a4e 0x1c641278da8804b) (w 0x26a447680ed018a 0x20f46a4830905aa 0x1f9c012819500fe 0x2b52012c195004a)) (q (w 0x11fc65f83590a56 0x1c6448a419580da 0x26a447680ed018a 0x20f46a4830905aa) (w 0x1b40128d7500fe 0x125438684288383 0x1b46ba83770382 0x9403f84090056))))))) (q (q (q (q (q (q (w 0x92c1278da68383 0x23b407680c50e32 0x352418482d51352 0x8b2124c07f107a) (w 0x8b63468a9b131a 0x184c19e8409032a 0x1b1c0e0854f00fe 0xc245918510832b)) (q (w 0x25e43138307072a 0x6543f985fb0dce 0xac21182490fe2 0xfe403685670812) (w 0x960e0802500fe 0x194c2da81e10ab9 0x15e4440407f8cf2 0xfa41fa875306ca))) (q (q (w 0x159c2fd828b12ee 0x6560d386e70d8e 0x64c462823d0db1 0xc434f84ef033a) (w 0xfd41818007001a 0x35340ba863107d2 0x2ce410f82090ba2 0x1b9c2b381a5032a)) (q (w 0x9fc123828e8327 0x82c3c581450582 0x351c1fa877503ea 0x65659c821f111a) (w 0x17ec23e82c71b5d 0x9fc12387f8834f 0x82c3c281450582 0x1d4c1fa877503ea)))) (q (q (q (w 0x87c0ca8573109e 0x13d427781a71672 0xac22183250882 0x940c986e70022) (w 0x1b20cac42300da 0x28aa0d3c0250752 0x110c27a81a7066e 0x69e0ca806d004a)) (q (w 0x1b6c6d786090b69 0x442fd812316ca 0x6541d441c18dce 0x108c0c981a70382) (w 0x22620c9c02500da 0x620cac84f0af6 0x92c22541a7801a 0x1b434281931152))) (q (q (w 0x211c2254193804a 0x159c34288a90886 0x1b40bd8c3d0a46 0x3444690863e8383) (w 0x358c0bb8834843f 0x177a0bbc5230cde 0x91e0c4823d89ce 0x5ec0ca82370382)) (q (w 0x1024342802b1152 0x8520cac06d0ace 0x325434083090bca 0x1ebc47641c197e6) (w 0x207c409836704b2 0x263454d84dd0382 0x1b42b384090bbe 0x2f34109863b0c6e))))) (q (q (q (q (w 0x624020802b18be 0x17941658c5e8383 0x2fcc64a86810612 0x856293854f0056) (w 0x31ec2ef84dd0e7d 0x1a344c6863f02c2 0x203c4098827103e 0xac18981c1042a)) (q (w 0x153c03685670812 0x940c981890a4e 0x203411e880a82c3 0x108c0c4817702c2) (w 0x1b42b384090056 0x58600380250326 0x84c3ee87e904b1 0x10ac162847f043e))) (q (q (w 0x149c020854f11da 0x1fc454d868d131a 0x5de61a84090056 0x13741118a6706cd) (w 0x1dc43a083630c7e 0x30d40bb8bcd0f5e 0x1024346898d1536 0x153c0c981950c26)) (q (w 0x5843f885270082 0x5843f9802b004a 0x91c50e41618326 0xac0b08daf146a) (w 0x9403685670812 0x2f242e341618326 0x1ebc1d9876912d2 0x5de34680d10192)))) (q (q (q (w 0x28740158a1b1469 0x70603680250326 0x26a410f80b104b1 0x23b4215834108fe) (w 0x1b42bc898d0812 0x8562048d308163 0x88e42883590459 0x6543098409042a)) (q (w 0x149c2a780250326 0x211c40f42158382 0xb14058422d8fd2 0x102454d868d11da) (w 0x1fcc42388288163 0x70429181610ace 0x1b422180250326 0x2c40bb890e846f))) (q (q (w 0x184c2b38443045a 0x2f3429185270a9e 0x26342048a9b00da 0x5840e082150d1a) (w 0x8dc0128193032a 0x65430984090446 0x149c2a780250326 0x211c41340b18382)) (q (w 0x148c01284430fe2 0x58403685670382 0xb22058c02b0162 0x9411d802b1436) (w 0x96058806d0326 0x2ec62582ef055d 0x2c6309854f0eb6 0xb3c16884730ed9)))))) (q (q (q (q (q (w 0x1a3c22f86ae82c3 0x64e1e78ce082ef 0x19fc291858311c1 0x19ec2798b82832b) (w 0x8563768b528383 0x19da111c0db1739 0x124429422d8b22 0x13c428942378056)) (q (w 0xfbc19c423b87d6 0xda42888b9308a2 0xaf211ec6550c96 0x1fc2123c27f028a) (w 0x77c2ac41138226 0xa5c1a341d983b2 0x166c33b42498692 0x9663e58518849f))) (q (q (w 0xa3e28a83890a31 0x1e52092c1250541 0xe3c575407d80fa 0x24bc5e7429786aa) (w 0xb1e17f876e858b 0xb2620b849f1825 0xb2e07a841d1179 0x2a4a181ccd10e71)) (q (w 0xe144a643078ad6 0xc4e16e8431199a 0xc962e28cb1198d 0x2d7219bc3dd12b5) (w 0x7fc17543398dce 0xbee17d84388683 0x492116c6630459 0xe2c2a341258c8e)))) (q (q (q (w 0xcac0418ca486a7 0x13c4600435988a6 0x1a6437a4365865e 0x75c4da86aa86ef) (w 0x95415f85c703a6 0x2ab454289030546 0xd621c1c73f0ece 0x37c6d143b381f6)) (q (w 0x11161cf83668857 0xa14239c1f70a15 0x75c2ac447d891e 0x74e0ec82bf03a6) (w 0x150c2a581790b45 0x11fe0a7847c83af 0x2152246c4af10dd 0x6dc1d1449b86e2))) (q (q (w 0x290c54c8c570a12 0xafc4198afd14f2 0x1d820dbc2a70292 0x4a1d1c4ef09ea) (w 0x24a2042c0eb010a 0x20412b40eb8dda 0x64450044dd821a 0x139e36e89d089c7)) (q (w 0x287c65380d90031 0x12ac17d4517882a 0x14ae07c883885f7 0x62297c4f70935) (w 0x23a206dc0e701b6 0x39e34f84f7022a 0x2ee419487fb0031 0x19ec27b8bca8afb))))) (q (q (q (q (w 0x166e25588f68b23 0xd5a2d5cb3b00d9 0x178a029c06100a6 0x943ce45b5872a) (w 0xdec3bc45df8f3e 0x3f634180fd13ba 0x178e430802510a5 0xdba304ccd71205)) (q (w 0x8dc430402d805a 0x183e25481da846f 0x186619a872b1071 0x2fc220fc41f002d) (w 0xed420045e18bc2 0x189e37585808803 0x32226c44d17a9 0x24f43c042fd85fa))) (q (q (w 0xe361c684008c63 0x1c92200c3f70a35 0x241c289466f8506 0x1e74015879e8cef) (w 0x1aae2dc89548d2b 0x1b7625984a30019 0x27b2162c3f90589 0x92c3f0470d890e)) (q (w 0x11f60bb847c8e33 0xd72399c5b91001 0x1ce61ad855f1246 0x1572304c9c10c11) (w 0x2363f581b1011a 0x1ccc38284250b3d 0x11522cfc5770b72 0x3e400c470581ea)))) (q (q (q (w 0x5c35b853a8e67 0x12c4256800d0026 0x1ade3998af48a77 0x146c4ea84ef0aad) (w 0x2bd22abc1590a2a 0x1dca35bc6b701ea 0x14c43554733882e 0x283a298c5b91552)) (q (w 0x3843c946ab93fa 0x1f7416e87de8e83 0x1b744ef82ce8e8f 0x1d9e6cf85b28dbb) (w 0xfbc1f18bf90179 0xcb44fe835a817b 0x1dc60068a168edf 0x1ce23b9cd5b0fe1))) (q (q (w 0x25202ec05100ba 0x28e05480a3038a 0x128c0d3c013034d 0x69a0e2c4b313be) (w 0x55c20041a7802e 0x10061fb886e82af 0x1ce630384f91295 0x69a3b8c0130ee1)) (q (w 0x69a3bac4a9097a 0x107a25bc4a5096e 0xfbc0d3421d843a 0xa846348124883f) (w 0x1d4411541258c86 0x55426247519552 0xdc41b485110a32 0x88e25782228f0b))))))))) (q (q (q (q (q (q (q (q (w 0x1aa62dc86a90ea1 0x1aa23a8ca030fc5 0xd043f6478b84fe 0x1e561fd83f90efe) (w 0x14541f784ed03b5 0x10ea3ccc34f0a36 0x1a6c2528669016a 0x1e7627b81da816b)) (q (w 0x252a3d3c8fb086d 0x19ec27c86c50772 0x1ed60f980a08f5b 0x23223e6c4f903b5) (w 0x1f5628c851b09ea 0xfbc1f182c903b5 0x1fae3f788a9165e 0x23240ed84ef0a29))) (q (q (w 0x1fe63a787d507d2 0x5fa3fdc5891765 0x1774255852101ba 0xd7c2a18951005e) (w 0x19b4179883f0a46 0x159c5978b3b0fd6 0xc8c5e040dd8fde 0x2ce405d8dae9003)) (q (w 0x1c743b583629017 0x6da1b1c3c50a02 0x5dc0fb41b789b6 0x224442b879c83ef) (w 0x1e7633d87b11006 0x2cc2406c06d0225 0x19641aa835f0072 0x19b417984370832)))) (q (q (q (w 0x37606e88a8906b 0x20fe08680f304ad 0x1f9433685231711 0x1482428c5b70b72) (w 0x10545bc8c7713b6 0x10dc0288c7490a7 0x76c5a382ed10a6 0x2c3c20a8a5b0cf6)) (q (w 0x21563b989c690a7 0x232430c88370875 0x19fc3a285230cda 0x10542b38b391b5e) (w 0x21be13f890e8c33 0x27bc0ed84b11a01 0x3ae1fa80ea9103 0x180e3018ba10dad))) (q (q (w 0x26ca441c48f1365 0x13dc37f488584fe 0x11ec28246ff86e2 0x11c63368470912f) (w 0x9bc3b985d30429 0xbee07182fa842b 0x83e1078b8b0c15 0x166c3ee80290301)) (q (w 0x23f2014c90f0212 0x1df435680c51322 0x1d8c01487e50b8e 0xb040fd8d2b112a) (w 0x132427987e1057a 0x1f542d885110efe 0xfd41bc86130fd2 0x20cc3f986e70f26))))) (q (q (q (q (w 0x187a014c7df042a 0xafa10ac5ef14ea 0x6d46ab45b19b22 0x9ec3ab82c10536) (w 0x95e1108256836b 0xa620bfc22102fd 0x88405f42998442 0x182e1108b72817f)) (q (w 0xa4a356c22117e1 0x88408042938442 0x4b6110812c8203 0x8d20e4c2210391) (w 0x8841cb42358442 0x19461108650872f 0x137235ac2210d69 0x8842f044dd8442))) (q (q (w 0x886110883e8bc3 0xb96172892b1211 0x2be0c180af0e11 0x343a0c1c24d10b1) (w 0x22ac2ba806305c6 0x17bc2f686cf0c66 0x24e430440638da2 0x1a342dc8c45197e)) (q (w 0x344013822e85c7 0x1c2606f8a86804f 0x1a3465f8c450c11 0x1d5e1548cee8c13) (w 0x335412d8a7519b1 0x23bc6638c450c3a 0x1d8e3468ce511ca 0x19e436f83770db5)))) (q (q (q (w 0x60c015886086ef 0x107e1f1841e8307 0x1e9e20a866d0f4d 0x15f2337c2750cdd) (w 0x1b7a2bec3291762 0x181c2c7853d0486 0x196432a845316c6 0x14f6194867f08a2)) (q (w 0x1cae29186790e55 0x107a3eac41514b5 0x166a41fcc9313b2 0x5600a80fd01b2) (w 0x582127c665049d 0x2ad464881618022 0x69a00ac015082a 0x2072157c2af0c26))) (q (q (w 0x332a332c0151896 0x3e4229485989d2 0x1d1440e489f8656 0x2072453c015082a) (w 0x19941574015802a 0x14400c42af914e 0xca441f80b306ae 0x190400a875b1566)) (q (w 0xfbc176859b11d6 0x2d1a00ac415055e 0xb3a028c32b15e2 0x2ce64880d90022) (w 0x324406c801106d5 0x166c475864100a2 0x14620a83ef05da 0xcac22c8a0b0025)))))) (q (q (q (q (q (w 0x93c0818110855f 0x641668b47107a 0x2b8c20a80850166 0x36464880510a9e) (w 0xaba00ac0150022 0x190421b82cd01f2 0x324406c8011002a 0xb3200ac051082a)) (q (w 0x21421c82f50022 0x105400a843b0c82 0x2e423a408580a2 0x21400b84ed1796) (w 0x10ec3208643039a 0x5620a8051002a 0x222a028c68d1939 0x2234447887d134e))) (q (q (w 0x208c2b48826810b 0x3d422c40b39036 0x54255849f002e 0xd5c623802c8173) (w 0x10541798b75005b 0xb621a802c8207 0xb5400881030165 0x21420a82a1087a)) (q (w 0x7343418103005a 0x1de43ea84f10e8a 0x105400881a7083e 0x12ac24f84ad08ee) (w 0xdba042c0b9002a 0xa8420a802d1186 0x13c419880110646 0x2141fc80b9002a)))) (q (q (q (w 0xd542ce88c8805b 0x1d5400682cf059a 0x2141fc802d0026 0x5424f84ab0172) (w 0x12842588778802b 0xc245bf88b0805b 0x1b9c2798a0d117a 0x1a7c27b86d4810b)) (q (w 0x13cc12c40b38cf6 0x1c743ac84ea8173 0x4462ef87a88207 0x73603980f90219) (w 0x93e06f80d706d5 0x18a212ccaad0b51 0x2fda0e1c97d0386 0x121c442827f0bfa))) (q (q (w 0xfbe0708b7485eb 0x5f42a581d1007d 0x5f66458256807f 0x20320e8c89b0fdd) (w 0x10d63f087f31276 0x2e642b387ef08ee 0x19b432c803f02fa 0xc9c1db88c7059e)) (q (w 0xd5c1af85970772 0x2e8c3fe81b305e6 0x243c0088655082a 0x1414268847c807f) (w 0x1f843f187730f26 0x71c052815a82fb 0xe54086854b02fe 0x127421984b90956))))) (q (q (q (q (w 0x105419d805b00be 0xbcc1ab835f0b06 0x243c1cb80110ffa 0x105c01f87710cda) (w 0x2960d986591746 0xaf40a3898f10f1 0x13f4378828f0f72 0x42414e892103ca)) (q (w 0x31419d805f048a 0x16dc2ee85d90fae 0x2945cc86510976 0xcec029890f072e) (w 0x164c2c1803f0ee2 0x6cc1af83570b2e 0x197432782f30cda 0x1ff420a84170cb2))) (q (q (w 0x130a01fcba30022 0x165c3f7405f8712 0x56e1d8800c814b 0x1f8c4ad8b3d0f11) (w 0x11dc1c4877107ce 0xfc05e83c3082a 0x5fe5d184170022 0x1e4c0e3c2891105)) (q (w 0x3143f887e303cb 0xbcc0bf8b990976 0x105c008803f017a 0xec43b840bd9746) (w 0x166446f835b0716 0x105c32c82f30cda 0xfc5d180110ffa 0x182c488815a82ff)))) (q (q (q (w 0x7420adc65906b6 0x2f40ad8597082a 0x4401f87fd05e6 0x243c0bf8ba3082e) (w 0x101444d8776807f 0x71c43540bd8712 0x5320adc85d0f3e 0x22643c787ab07ba)) (q (w 0xc9c25b87e303ca 0x2f623b80bd06ae 0x12ac5fc8a59034d 0x1cc60982f30592) (w 0xfc0d58ba30032 0xf9c52c414d8cda 0x4fc26a850482ff 0xd5c02d803283a3))) (q (q (w 0x56c3f181d10f92 0x31405e817f096e 0x2e42019c07308ee 0x11a402f40bd8b06) (w 0x20042298357096e 0x56e03980f90656 0x5d404a40338066 0x9b4101819d0142)) (q (w 0xa6424d81090566 0x11b4235865b0dea 0x1014266895108d2 0xe2402f806100b6) (w 0x3bc0d9835b0eee 0x1a1401985990496 0x2f45ba890f0022 0x640a6815b00e6))))))) (q (q (q (q (q (q (w 0x304c33681ab1746 0xce179803f07de 0x71c44e405b904a 0x31412688770f52) (w 0x2dd448783b1096e 0x304c01983ef029a 0x2941ad405f807e 0x64019807300be)) (q (w 0xfc33681ab1746 0xd7a02fc05b05e6 0xcc02d805f014a 0xbcc5d1801900e6) (w 0xce01f866d0356 0xd7c1aa8073059d 0x17e0a3850a80b7 0x11dc1f7824b1032))) (q (q (w 0x16c1fe83f90786 0x445d1866d0356 0xcc2c9803f1826 0x17c3f1406185e6) (w 0xf0c23b83ef00c2 0x16c1fe83f91826 0x2e8c33681ab0b26 0xbcc01f80330022)) (q (w 0x106420b87708067 0x16e49086d6807f 0x8ba02fc5830e55 0x4d2010c1210042) (w 0x1fc2030c6990da6 0x1e4c0a787d902fa 0x1fc424780958fc6 0x44a052c4ff023e)))) (q (q (q (w 0xcc59c40bd8736 0x286c05e40ef9aea 0x25c1e4809c8213 0xd2c1458b38812f) (w 0xde416d83d303b6 0x119a04ec7dd00d2 0x43c207868f0906 0x22404b809d1206)) (q (w 0x1c845b6818100d2 0x7540fd829d155a 0x56416082bd0efe 0x1fcc37387f9027e) (w 0xa1456e87e30212 0x1f743ec87e9017a 0x11c40ed40698f26 0x22659c8daf1016))) (q (q (w 0x1bdc04bc0fb0fad 0x4fc420409d8fe6 0x1f5a087c90f10fe 0x1efc26481138f8e) (w 0x1e4c04e810f0fe2 0x13a424c410f882a 0x1a3435787bf09c2 0x13fc21187d90fd2)) (q (w 0x1f9455485c3023e 0x29b4137843b0cda 0x105407084af02aa 0x1fc432b82d5002a) (w 0x1fe208fc10f171e 0x55408f87f30dce 0xc1428d410f821e 0x145c08686f11192))))) (q (q (q (q (w 0x139c3f380ff106e 0x1fcc0d3830905f6 0x13cc27884ed168e 0x2f7c34180fb0992) (w 0x1fb420a86850fae 0x328c04e40ff821e 0x5643c9877f03fe 0x43c3f680ff02aa)) (q (w 0x19fc07d837a813b 0x2ce459f86190112 0x28a044c015013a 0x384071806f0132) (w 0xda43d888c702b2 0x5044bf409d87d6 0x2243f080bd121e 0xfac05481f50f26))) (q (q (w 0x3cc3eb40a382b2 0x7d40d484c681e7 0x50406182c10236 0x1f5c487821b04fa) (w 0x3cc3c9837106d2 0x1bc03a836f0832 0x2741f587b10146 0x9ac645406f82b2)) (q (w 0x243c08d84350352 0x3cc20c821b0186 0x1f5c1b887b106de 0x10d455d86ae8147) (w 0x8fc11c890f04fa 0x1f5c0518075021a 0xefc04c851308ee 0x2f43c9806f077a)))) (q (q (q (w 0x2741f580890fc2 0x13d41a6406f82b2 0x1f8405e806f091a 0x2db2037c3eb0112) (w 0x120c3c8409d8dce 0x2743f988bf092e 0xaf43f681fb053a 0x1dcc1a0814b05d6)) (q (w 0x1e4c1ce87d90fd2 0x1f8405e8049013b 0x28e037877f0112 0x1944108221121d) (w 0x1f742dc8a070fca 0x144c1e1841f0c42 0x38432b815505aa 0x13d451887ed0892))) (q (q (w 0x28c2578a1b0fe6 0x2f4342806f0efe 0x1be1b880890fc2 0x13d451887eb0a25) (w 0x2f43428155069a 0x12bc03780890fc2 0x2f4518834c8147 0x20d2061c0890fc2)) (q (w 0x30c59f8b2f0fd6 0x30e03785670d0a 0x2cbc3f582f300a9 0x12434280dd167e) (w 0x3762b380890fc2 0xcc3b9837307b1 0x2243f080bd0092 0x30c23b80a30ace)))))) (q (q (q (q (q (w 0x1fca07fc06f01ba 0x1abc45f868b04ba 0x3fc03484c90ee6 0x30c23b80dd01de) (w 0x12405e806f0146 0x1f82037c0890fc2 0x1ef2051c0890212 0x243c062886f036a)) (q (w 0xb5400f80670872 0xc441a2834903a6 0x1dfc14587e701de 0xf0c1fa83ff03b6) (w 0x1bc46487d90fd2 0x1fcc37387f9027e 0x2243f080bd0146 0x13240aa8068803f))) (q (q (w 0x1f843ee801f0a22 0x1fe403788c90112 0x7e05187f30dce 0x76c2cd80e10051) (w 0x4fc00f833909de 0x28c3f986e70ff2 0x2243f080bd0846 0x112200fc06f1192)) (q (w 0x143443782c10aae 0x232404487e1017a 0x4fc00f87ed00de 0x1e4c3d1877e8053) (w 0x243a033c1551b32 0x2e6416a87e51652 0x19a034c8c90872 0x7c3f688c90052)))) (q (q (q (w 0x2243f080bd00de 0x14c1078d268053 0x324441b890f01e6 0x13bc0d382ed0fae) (w 0xa428d85130da6 0x374034886f1192 0x2f4037801f0fda 0x1f9a014c0890fc2)) (q (w 0x144442884c9163a 0xa43f986f1198e 0x21bc46480490d0a 0x2f4037801f0fda) (w 0x1d02014c0890fc2 0x1bc03480290f2a 0x2f400f80dd0fda 0x21ca014c0890fc2))) (q (q (w 0xd141a5830b003a 0x19b401f843705aa 0x84c3bf87e507ee 0xd0424b84830b72) (w 0x26cc4c7822f0456 0x20dc48787930082 0x1fa4062886f01c2 0x14e1e188c90fb2)) (q (w 0x10ec594866d0fc9 0xb541c3803f121e 0x1fb446480530872 0x2f400f80dd00de) (w 0x2243f080290fba 0x4c41378530807f 0x69c47d83930fca 0x146c28986f109de))))) (q (q (q (q (w 0x1a14070865702aa 0x1fb403788c90092 0x1f8405e801f01ba 0x22d2029c03f0112) (w 0x32c010815d0272 0x604001800101d2 0x243c0ea81fd0e42 0x5045568c110582)) (q (w 0x1fa40ac85130992 0x1f7403788c90fb2 0x1243b9803f0052 0x14c3c983410efe) (w 0x2243f080bd01ba 0x802001c01f0fda 0x1c9c48183cd0796 0x225c556889503aa))) (q (q (w 0x6d44bf82bd18ae 0x135413f81491686 0x1f8c05e87d90fd2 0x80200fcc350006) (w 0x16e42e1850719e6 0x1c9c5ef81730992 0x34ac44a87d70e26 0x1fa45df82c10546)) (q (w 0x123c00f87e10fb2 0x32c00187e3029e 0x9fc0e38d5f050e 0x8600187e3091e) (w 0x82014cab301dd 0x9e435786370d1e 0xc3f1848f1aa6 0x2a9447c402184fe)))) (q (q (q (w 0x19b43ee87e51b5e 0x13dc0ed8b79126e 0x1f5c3e384c909f2 0x2ab416082bd03aa) (w 0x1f643f480e10292 0x1f8420a80030fc6 0x9fc0108793003e 0x136c54c40218fe6)) (q (w 0xfe00187e30042 0x8a40b780af154d 0x3ec0148dae80a7 0x18ec11287d70a6e) (w 0x10e416a842300a6 0x11dc21d866d0fca 0x1f843c980e1082a 0x20b43ee4029803e))) (q (q (w 0x77c3f388d101ee 0x132447288a50be2 0x8bc29687d70f8e 0x331c53485c50052) (w 0xfc34687d90fd2 0x10e416a847b0916 0x11dc21d866d0fca 0x24d43c980e1082a)) (q (w 0x1f8400187e30042 0x1a344a3827f003e 0x1f5a010c90f0042 0xe8456e402997be) (w 0x1abc347850b08fe 0x1fa40db403f891e 0x2e3c3f040538fb2 0x19e01087f1003e)))))))) (q (q (q (q (q (q (w 0x1a63ce8803063d 0x1f8a037c1b70fe5 0x28e001808980a6 0x1fb44a284c90051) (w 0x1f8405187f300d2 0x1f7401087f1003e 0x1e4c00187e3029e 0x13dc05a400380ce)) (q (w 0x1ec4429832b0ef2 0x843f88a5d0cd2 0x7c3f084150006 0xc05187f28007) (w 0x107c28840039b2e 0x18740df82ba803f 0x4fc419402183fa 0x2f4c2c0826f1102))) (q (q (w 0x1f8402987e30dda 0x1f7c3df839b0fe2 0x2ccc3f680298006 0x2f5c64787f080cf) (w 0xc3ef80670fe6 0xd642c887cc80d3 0x1dfc66280970f62 0x1f7424383dd0fe2)) (q (w 0x5244a285050a12 0x19c58b87930fe6 0x1a42d587e10fda 0x365c00187df0a9e) (w 0x19ec279886880d3 0x1ec413286670dc6 0x8f40ed40a38006 0x14bc28887cb15da)))) (q (q (q (w 0x2be279867b045a 0x13cc33d823d15d9 0x153c27989e706d2 0x1bfc51881da817b) (w 0x13cc2a78b5d0cf6 0x3762798b868187 0x37404e85570efd 0x2f4061852f03b6)) (q (w 0x19ec05187f10a9e 0x1bfc11d81da813b 0x13cc33d8d9902b2 0x1dfc0ac853f017b) (w 0x13cc3f887930682 0x7043a484508187 0x144c2d184610cb2 0x13cc33d81550e5a))) (q (q (w 0x240c6778b0881bb 0x1fb406e80c281c3 0x28c04e86e50dce 0x19c3f980690fc6) (w 0x51412c40dd8a9e 0x1fb43ec841f08ba 0x47401b81d681df 0x1b145a085210cb2)) (q (w 0x1bfc20185410662 0x16dc2e085bf01de 0x11241e188d70c42 0x55405e85130efe) (w 0x2cec06180dd0596 0x1b9437387ef0fda 0x28c3f8854f013a 0x19c3f984f30cf6))))) (q (q (q (q (w 0x44a05ec0690fc6 0x1f8c05e864709e6 0x2f603387f300d2 0xc3ef80251b2d) (w 0x1a2445087dc81bb 0x943f786730dca 0x1f8c05e87e10812 0x1f7c03387f300d2)) (q (w 0xa9468d40678006 0x1b9c40881da80d3 0x2ec2bf85fb0516 0xc3ef80250fc2) (w 0x1f7a05ec24d0fde 0x1fc43f18003191e 0xa43f98bd7017a 0x1e1a014c0670fce))) (q (q (w 0x32b420040bd87ae 0xdec3c981db02ae 0x1f7c48780fb1872 0x1a9433f824d0006) (w 0x1f5c077c1590476 0x1f743f680bd0fc6 0xa445488b90fbe 0xc03387e7049a)) (q (w 0x9fc0a282c0817b 0x1dfc224890f01e7 0x2f601487ed017a 0x341434585ed043d) (w 0x9bc66e40f78d86 0x22ac2f680f71206 0x1a4c03486d11342 0xde42ec82a70d9e)))) (q (q (q (w 0x1fcc1bd81db1532 0x1f643f480a306ca 0x199c3f6867f0a4e 0x1f5c07d80bd0fe2) (w 0x93401488a91172 0x2f600180670fce 0x1fb405e8ca90fc5 0x2562014c0290fba)) (q (w 0x29417a870d0096 0xe6c20480250fc6 0x9343f787e104ca 0x3f2025c0030fbe) (w 0xd542908ae905de 0x2c420f87670d56 0x160c29187b11896 0x2ba2052c3290cfe))) (q (q (w 0x3e33f800f13ba 0x59c01783530809 0x16cc1ad83f3076a 0x248c35540b185ee) (w 0x3c05885210ede 0x2a7433f85830a46 0x12c007c0a50652 0x19c3f380290b06)) (q (w 0x197c3338ab08163 0x116c02f82410486 0x6dc3f984f70d3e 0x2943f180b10836) (w 0x12c33f81950652 0x93429180290b06 0x1f643f480670fce 0x132420d84508053)))))) (q (q (q (q (q (w 0xa400783290cfe 0x1f7c17a890e801f 0xa2025c7f10006 0x404487405f89b6) (w 0xf5c30d85b70bea 0x17ec43487ed1152 0x1ec42f2805f0fe6 0x19fc29180290992)) (q (w 0x13fc126800f0fba 0x17d2033c04b0cce 0x6c448785db0202 0x21a4156837703d2) (w 0x13243d887f317ae 0x3264333824d0052 0x19c26d85230aba 0x19fc01484ff0096))) (q (q (w 0x1d8c2f786088097 0x1a8c0ed406786fe 0x1ec42ed85d90362 0x186a052c67f0a46) (w 0x19c08183ab078e 0x2943f88cbf02d2 0x22a43eb890f13d2 0xa43ec87e90fda)) (q (w 0x93400787dd0886 0xc2402580030fbe 0x19fc291855b065e 0x1a8c0d840678b6e) (w 0x1f5c33f852313d2 0x19c2e885cf03b6 0x148c2ad832f0f62 0x19450440678cfe)))) (q (q (q (w 0x22a41a2834707b6 0x10fc0f081eb0fda 0x326412687dd0322 0x301c2ad83090aba) (w 0x7bc01e8aab17c6 0x19c2a1854505aa 0xc00780290992 0x19fc2918c990ab6)) (q (w 0xa426487c6807b 0xf63eb803d0c8e 0x191c48787c704ad 0x19e12680290992) (w 0x37c35a81c90a89 0x1fcc2fd81550d6e 0x148c01484c90f62 0x19c01e804b0fc6))) (q (q (w 0x1f7c61c87930d4a 0x6942f040a58006 0xed423086250c22 0x1b1c0aa85130a2a) (w 0x1a9461c8793014a 0x1f7c29180290992 0xf402587e30006 0xa4c5e940a580ce)) (q (w 0x186c2db86ac8163 0x144c30883c3034a 0x2ed43bf81590476 0x28c05887ed1152) (w 0xa426480a50fe2 0x93400787dd0a46 0xf42f2804b0fc6 0x1f1201ec90f00ce))))) (q (q (q (w 0xa741bb404b890e 0x19e12684ff1a2a 0x2f1c0c98ce3057d 0x29626784d90292) (w 0x25bc3f880a30fc5 0x2c600187df1872 0x15fc05180ef0fe1 0x2f63eb803d0fe6)) (q (w 0xa7462185e506ed 0x13640a480a50326 0x149c3ec87e9099e 0x93448780290992) (w 0x1f8c1eb80030fbe 0x1f8c1eb804b0fda 0x1fcc2bf87ed017a 0x3c3ee803d0ace))) (w 0x25c0030fbe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1745064),(2,1769950938648330244),(4,123708816728197),(6,119860593524869),(7,8523427207329189798056),(8,163),(9,119860593524871),(10,123709488275657),(11,119860593524883),(12,131951194325124),(15,77380107905923624480751817),(16,508967238012223533),(18,123703179010133),(19,46733271146501),(20,125908846706782),(21,16979255381),(22,76472860120872193237770402),(25,15369674953),(28,8560320698775479427205),(29,604184865318429938479321612437),(30,8560329707624001626280),(31,4612122903879153352733),(34,161631296610313),(36,139102516093015),(37,69823915682440720610893950),(38,3911029531088892821543),(40,314474552710721136029979852844),(41,11275329633),(42,1044949476249731207),(44,13825794191),(45,633902378359595186575514108066),(46,70126220915305778919956615),(47,1031445272222228577),(48,631425893596650097140116676770),(49,1416262035549779929676059178658915905859698741),(51,631421964366411450602079658001),(52,69826572435503),(54,6980034645),(55,1144006671443173442),(60,923348437818286213),(62,905311496569012357),(63,631425288912419899384035377314),(66,631422266118178911165864534114),(68,15033761919),(70,40878466961410819600947843893285896328),(72,1139537714687090857),(73,9298240003512342618217),(74,9298167937125164744796),(75,14429782167),(77,113262516625542),(78,633902377584737349994080960615),(79,468425493705203782),(81,9408979014206778736808),(82,2292174757820923648399185241686069),(87,5192928283218981977203291893457064),(88,9408870922864092946461),(89,1153061708313092311),(90,626464763342024317485643481222),(91,69823915677937124003561619),(92,9445881507353758130336),(93,1085494519158989007),(95,100067571884085),(96,74357940935338842264133787),(97,5172638440232512443349571877437553),(99,119860593524918),(102,631425893117043759520488333460),(105,1918587496001439842308),(109,1080981019094589574),(110,15100870743),(112,20771337580030681127386425495774412844),(114,4612194980717128228937),(115,5172559208745083154613084496306308),(116,3837377671029682577413),(117,1139543211977195725),(120,609138438975003871660595593416),(121,68723033899025),(129,2555846082366163931531987982581826),(131,8389304349),(133,140204712927451),(136,9150598488138068492316),(137,122060220809384),(138,9224371956933029240979),(140,46733808017437),(145,77077913371531361771659426),(146,633902378212016725990781411528),(147,1148541614467727558),(148,1035950524204638342),(150,623988277066311086771828523061),(155,52230963560471),(158,77078356138405333248000157),(161,508960090381426717),(174,247607957346947703477347958790),(175,1013431976714698897),(176,118207298977924),(177,1099005867796832419),(178,70126220901799928511668391),(179,1085487370991116421),(180,563012081533165641),(184,1315079681447600132),(185,1315106069726666756),(187,68725852823612),(189,1080990367828877417),(192,1787980734951661572),(193,9335088446873300566118),(197,802216581217963559589350285382),(198,563017030140862524),(201,436895898267099168),(202,1040457422434017446),(208,18611342099260499994968271632409772081),(209,1769972931565568044),(211,131956026753228),(215,14362280022),(216,102266259734690),(218,68723033874464),(219,69826102698050),(221,3984965149812410785837),(224,1148541614467727495),(225,42540468506038256817591281268511187106),(226,1080987620459790493),(229,626471413245770012429454573768),(230,968384431541878919),(231,3984965150914137202761),(236,468430990793498671),(237,119860593524904),(241,9408942992007232037030),(243,1108007568553976006),(246,628947897750361596845895565510),(247,116561655931021),(249,16040190086),(251,309513725204126660185437995040),(259,262473816140686350512724017158),(262,3099179117818564100100),(266,4686022496006152257583),(267,1108007568822427809),(270,74357940935334443680751763),(272,74959599642773088608747573),(273,1099002018432000147),(280,77380144848943670346965168),(281,8855473069064907989020),(282,68727664894005),(283,1139537163924217958),(285,8302025743298712567953),(286,633901168695811224612172914893),(291,68723637919761),(292,802216581217963555740656402436),(294,249),(295,923326994590113926),(296,4949474988141426546028659145416852),(297,2039860),(298,468430992873742368),(299,136351657033781),(306,139102583947432),(308,76775645023141753464930473),(312,12819243040),(320,1182081069604079713180101155827970467391127618),(323,563000534513369133),(325,1148550411634614491),(327,1153045214564819104),(328,4161183773),(330,69827176570927),(331,70126110248358183530209478),(333,68727664902197),(336,134705074331846),(343,8302003219252859027591),(346,905315893877219460),(353,9371513496330056687701),(354,633898146455049152787792527496),(355,1031442526463230085),(357,140202833797267),(358,887298196832829572),(359,896305396087570564),(360,950348591616016516),(361,124804368744580),(364,4612154448320548937801),(367,5111761501465224958596606862622853),(368,3837377681477190885412),(369,21104030014092485191244337916989161525),(370,454910295165534213),(371,72544072604069134605844649),(372,563000536124137532),(378,8560320643241886785589),(381,123709353992325),(382,1031444175261311109),(384,1026937276964864197),(385,172881721430971722681350956225606820675628),(387,544994935452770372),(390,508963389319012425),(393,2211045120614873819911350741155844),(395,508966138500882449),(397,2080894),(398,807170154911494033511581073480),(400,807168341448901064183173947460),(402,4686036001857030864941),(408,122060220784775),(409,414377898989232148),(411,62128917282833),(412,9408924968812025708745),(415,10773348928149528936452),(417,4686017992406793510957),(423,9445746393866841956512),(433,1416263396513094116433585431682831959747797058),(434,1040455223410811063),(435,15053020595190753755202),(437,923326993851793540),(439,932334193106534532),(441,77078319244940828349309135),(442,986377388634980484),(446,9335097462319832473769),(447,4686036001855420047430),(448,1148557009174143191),(449,170159794802603161202390842403432008532000),(454,8855513638850856026253),(460,3984965149814021595209),(461,8322211925),(463,468430991934496847),(465,9408852910117939150934),(468,1035937877672796265),(470,8302034753246343700625),(471,1098999269787607236),(473,67103315993887755591721105),(477,131406069620886),(495,2271892346101135253292025345753104),(496,74357830281905344559308966),(505,981899631222128785),(512,8302034753246612136081),(520,900819989153325161),(521,13503584177088541343790),(527,1080987620258488521),(528,13429734148748914237484),(533,720662262109577349),(540,120960574849172),(544,140200551833772),(546,8275485593014081778220100504617026),(548,92368641335345),(549,1080973873946501225),(550,64987548226606215304986790),(553,122060220711062),(555,135254360244371),(556,1013428127551529110),(560,9003056068993060839629),(569,309514329667076999896671682592),(575,4612122917074501124125),(603,1139542661952872654),(608,1135030266232471708),(613,144297005627761392682585259239464449179680),(617,77078356133924276428005582),(619,572010485164662857),(622,74960116151608252793233461),(623,12282298420),(625,2765627282348515136979992306482097869517291654),(637,124809201172684),(651,9335133488917090312326),(656,92368775725188),(658,486445391383535689),(661,127008023134343),(664,64380760693736904388812860),(669,9335065932723857768561),(670,9408879931166014693577),(672,8486484173537817460935),(675,1062977070777794724),(678,6510313559),(680,1080990369707925609),(682,69822882408029478682918998),(687,1071984270166769830),(689,468429892288651341),(694,1153060609405583580),(702,8855477605105967636676),(704,1153060607929049303),(707,138003139313814),(710,74357719601440902302277839),(712,140202431144086),(719,37783101282028116576337973),(724,279808000370424893023302664236),(727,9408884439714182652111),(728,38387564205351728073539616),(730,1135037413527888044),(739,13429734148748914294828),(740,13429788193594314162220),(741,37480722248663321169739820),(753,8486515701484524347494),(756,1148557008301646014),(760,314470321470415540720478142508),(763,887277852243435580),(764,9335097462319832735908),(769,633902378359595188228338614447),(770,1130521714037350462),(775,9335047910078071242909),(785,9335178533710396661980),(787,1139547610023682263),(792,819734304602423328),(802,9445872501254350430382),(804,139102583947446),(806,37783470270965980770877486),(808,40546241087151246336802813209816137781),(811,123709353918621),(816,75566055071188231870718099),(821,1013431426018992285),(823,1842040974185308206),(824,77077913376038260135559344),(826,463922444504735795),(827,4990029902619489869780970703560837),(842,1139528367697264668),(843,563003284903239712),(852,37783101295547712356712501),(858,623994324093756107127457480757),(859,8855477608954727776388),(861,9798992004),(864,1153060608667254972),(877,1153061708313116862),(878,68010231742054406217244806),(884,1842034377115516977),(887,9335137996365948010660),(892,436900846605959197),(893,1751958533056086060),(894,119989687954832939647385604),(895,9408947489558740263112),(896,14352044320389790793794),(897,1842008532686258180),(898,1108007568553951379),(900,7231862353554427674757),(901,3350805),(904,3219749),(905,3252517),(906,3350821),(908,14362796118),(909,3837386691974577856580),(910,14499618272979467206722),(911,2515281263158786803703400460992540),(912,1783483730447679532),(913,1819512527466643500),(914,1842030525603495980),(916,1148557009375502524),(919,995412629462950021),(920,14647097636781151133702),(921,1098998719897116820),(924,77380661434359820211380431),(925,3318087),(927,14942340130748496445506),(929,14610298737421724516418),(930,1040455223410835663),(931,954873083440439365),(933,1040453574143418569),(934,572019282331631663),(935,9445818456958840709280),(936,9187577554571059249248),(937,981897982156275784),(939,21104029996757394931255398484958101548),(942,1143994578694602878),(943,76473634987712128990503090),(944,981902380337037398),(945,314474553079809162984198832194),(947,8560302679977648242821),(950,100065357119620),(952,981900731069595794),(953,138549740666941),(954,1139542661952815261),(956,8043748802220925706402),(958,1031448024021835924),(961,9335137994716478775460),(962,77380550627781392973037775),(965,4612194982366664106037),(966,563009333156831302),(972,77379554481079565491175584),(973,8892344073304957108406),(976,16644489384),(978,4686017992406457950253),(979,8449599697538193727694),(982,9445881522746920943823),(983,15089819494550180372486),(985,8523218961),(986,72239811696543703319511174),(989,3837377668281373466660),(991,8523849822),(992,69825498677328),(993,1085493419378811013),(994,6510313552),(995,122060220809399),(997,1153061706769506511),(999,4685981958661636407358),(1000,29140279623709),(1001,6510329936),(1002,1148536116775346377),(1005,8560329705973257527465),(1018,807209142769176605302465347656),(1019,34156176262752335741722694),(1021,8892402627247341117606),(1022,950370033166598281),(1023,9408979020804720935127),(1025,1148557009375387855),(1026,436895898602676297),(1027,14905478176593488027680),(1028,9445881522748867313852),(1032,77380144857964065217847501),(1045,1148541615004549255),(1046,38387896246746154290192452),(1047,436900847076106313),(1048,572019281593180192),(1049,8523317280),(1052,1040449725516660871),(1053,107),(1056,69822545395741),(1058,14966071388),(1059,574474002033391393988452622470),(1061,2150175607069564678944540112306220),(1062,34088954470432),(1066,76168525444361773663297565),(1067,1148557009375371469),(1068,2576145827059595894476409508675630),(1074,77077913371529712034717864),(1076,633902378470275654318923940002),(1079,1024061),(1085,1040457422299537541),(1088,633901773564549399349011218592),(1090,68725651185684),(1091,53331616145440),(1096,631425893670518139329705582754),(1098,213862125658156),(1099,563003286044237856),(1103,122060220735623),(1104,463922444504809545),(1105,1080990366620917865),(1106,69827377741886),(1108,1117024662406365289),(1109,69825297276990),(1110,1000287592003346619396503273478),(1111,572024230469492798),(1113,77380661434359819607163062),(1115,14942340133497879494722),(1117,100066027610165),(1118,1148541614467727510),(1119,69827377725500),(1120,4686036000755170132021),(1123,959380530956247174),(1125,495453140528439366),(1126,4612172464368527114293),(1127,69822882403525879189782660),(1129,9408979022454189686972),(1130,5132068673496107380244853863981089),(1131,4464621033075656753200),(1132,999917328266281095),(1133,8892375591354986168456),(1134,8892375595753301155976),(1137,1040449725517078678),(1139,12819284141),(1140,7933005284632488460420),(1143,69827377872958),(1144,1031448024156020871),(1145,9408852905719019782279),(1148,20771337609746077662833545067477958688),(1151,9445872508951536042172),(1152,631425893670464097783578378397),(1153,262470492037476332793191841836),(1154,631423777164660360175984369734),(1157,68727664525357),(1158,7674732831760427630725),(1159,52),(1160,9335097462319832735945),(1162,1277980),(1163,1044947826982305928),(1164,2039976),(1165,9445872508950931939516),(1166,9445872508949925167261),(1167,959379434061930643),(1170,69825297342526),(1171,9335052421375286984858),(1177,46732801359901),(1186,508960090515644448),(1189,9445881522749001547998),(1191,17047142463),(1192,623995533130310267332200071364),(1199,8560320698775009263749),(1200,1139514621251829917),(1202,3984965149814021595204),(1203,75566866777478066511241399),(1204,69827377856604),(1206,77078356138405332241367197),(1207,53332018634781),(1208,1080989267109322861),(1209,68723033915412),(1211,9445818464106941382829),(1214,9445881522749001547966),(1215,68723033899040),(1217,62128917299217),(1219,572025878663045173),(1221,1026930678417760325),(1224,67623992074260),(1226,9408965512754617892927),(1227,309519165997544756919495245870),(1228,68725651431484),(1229,563000536661000252),(1230,4169419070955336572998),(1235,572025879736918108),(1237,819740900598718549),(1239,8855256863845388984352),(1240,463926292795432998),(1241,563000534983155732),(1242,554003234286264358),(1247,9076897086833086128283),(1251,572025877857533981),(1254,9445818464106941358256),(1262,118210789040275),(1270,50583374045252),(1272,563017031214735420),(1275,463922444504735766),(1276,74357498236005668240351430),(1282,9408879935013365555335),(1283,4169432575156343152648),(1285,1013430327111630998),(1286,1148541614467629206),(1289,9408965512753543241791),(1290,4464621031974131597329),(1292,1080989267109290089),(1293,8523849815),(1300,1026930674324349033),(1301,1026930678418055273),(1302,1080990367829262441),(1303,9445818456959444811983),(1304,1148550411231920335),(1309,37783101295547713162223652),(1310,4169432588350818648072),(1311,382843355748802580),(1312,9445881522749001416894),(1314,123314603042287727034376258),(1316,53332488708128),(1317,307042076661112988414421516332),(1318,53332421550148),(1319,9445881522747390746814),(1320,53332421550112),(1321,1080994217999442092),(1327,572019281996062790),(1328,563003286044188704),(1329,62871559003799854209179781),(1330,508960089911697440),(1336,8389361723),(1337,9408965508355497582782),(1339,2064508),(1341,307042983687519092713074475052),(1347,59243416400319521383055493),(1350,1835104),(1351,3837386691975785865248),(1354,468429892825489444),(1356,8523595835),(1359,9408924972110828986569),(1363,37782953708079925550268453),(1364,4612172464368527114300),(1366,8389091360),(1367,1148550411231879313),(1372,68725181653069),(1374,385041),(1376,69826370846779),(1377,9408979023553701355727),(1382,9335128966624020021405),(1383,2271899778577775274351287710793772),(1386,50583642480708),(1387,8560329699926614810760),(1391,1135007168165814357),(1392,37783101295547713162223684),(1394,68727060406304),(1395,70126110207819738898301060),(1397,70126110207823587592184006),(1398,633902378359595187678180262094),(1401,572025879736934462),(1407,3837359659931050475552),(1408,1842000837849948164),(1410,68726255427661),(1413,468430992672694351),(1414,53331683303456),(1415,140202431144134),(1416,88255422209552704338296836),(1417,1076486768202145926),(1419,53332622876701),(1427,9445872513900143747292),(1429,1067410293070250052),(1431,1080989266169765993),(1433,69826572509278),(1435,1260136400224025753728053108804600303204999200),(1437,1080990365681393769),(1440,92369514045574),(1441,6510272592),(1444,572019281391935567),(1445,307042983687519092713074475045),(1446,3837377684775725768740),(1451,508966138433806372),(1453,1098999269653364869),(1454,9445818456959444811977),(1455,990909029500035205),(1457,9408884439714182586569),(1458,9445881521099398504670),(1460,1013431976714305617),(1461,8302025743298712903840),(1463,8449545644995674964101),(1468,1098995421161300116),(1469,1148544913002610895),(1473,1108007568553951367),(1478,1139528917520589001),(1479,139102651064477),(1481,138003609215111),(1483,1148557009375518910),(1490,9003051565391419875492),(1491,1139534415481462938),(1496,936859236700815493),(1498,508967238012313617),(1499,1108007568822427783),(1500,127008023060627),(1506,609136020754357694537387278470),(1507,6510067772),(1508,563017029805056045),(1510,67),(1511,8892375602350102446216),(1515,1148557009375502556),(1518,9445872506202152755387),(1519,122060220833975),(1520,8523259933),(1523,9408979023553500029150),(1526,15053034108739421585474),(1531,563003285440069692),(1532,1013429776953188487),(1535,53332622778385),(1536,122060220711095),(1538,131957436235919),(1541,4161241117),(1542,8389115933),(1543,1148541614467629239),(1546,76473782561602588541460497),(1556,495452590638293065),(1557,29139474292756),(1558,954875284611965093),(1559,9335137996365679403184),(1560,463918595878494230),(1561,1139534415213011092),(1563,4058752127208774099017),(1564,68725181423645),(1566,1080989268317249641),(1567,508963937866604583),(1568,68726724927508),(1569,20605326119329653072614739004164243522),(1573,1040455223679312073),(1576,4464566973385440542788),(1579,53332622811168),(1582,1035953270835585129),(1604,8302016732800721682577),(1606,1112516666678870180),(1611,1148550411634647206),(1615,21103786620225480697436294949256937516),(1617,8523218973),(1623,3394583752918373408805),(1625,68723637919792),(1627,1842030525804879918),(1628,1044949476249747601),(1635,69827377856572),(1636,604184865318429859854844076052),(1637,279807395833728110513388732462),(1638,454910297112125460),(1639,277331515939669825596911108140),(1640,8523726907),(1645,14647012043646870560774),(1646,62126568210477),(1650,4612235519711716900941),(1651,468426593351049284),(1654,572019281995743291),(1655,2535563671855448907461402672087084),(1658,2150175605558518084890695901216785),(1660,508963938873499696),(1663,68725584339004),(1665,123156577378391),(1670,1076422440328437777),(1673,9408924972109151125670),(1674,62128917037073),(1678,495453140528185395),(1683,9408695262138332397718),(1685,217710416355372),(1691,77078356138431724748464290),(1692,8892235975917911220360),(1694,1157564204669861984),(1701,9003096601389706879145),(1704,8855464099249048592480),(1705,68726725247029),(1710,468430992873914404),(1711,563000534983155748),(1712,37782953708079374922121269),(1715,631419546256495266526410383522),(1721,9003051565391755419781),(1722,1035953269896061033),(1724,9039904516195933970589),(1732,307042076661112990063823175724),(1739,1376376),(1741,120),(1742,4169459613796068098093),(1746,819740899793084437),(1751,1026930677478531177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1adc2c880090ee1 0x1f8c16587c706ca 0x2ed42f280fb00ce 0x2c43c9804b0efe) (w 0x1ec43f987d7121e 0x15fc3f680290992 0x3c3ee803d0ace 0x191c46a87f08097)) (q (w 0x1f1c46082bb0c0a 0x2ed42d886c901f6 0x1f643bf844907b6 0x19dc35b40678992) (w 0x19c33f80fb02b2 0x153c01484c90f62 0x1fb42b3800f0fba 0x243c025803d0afe))) (q (q (w 0x3c26d87e2801f 0x3e3eb804b0052 0xf0c1ed815f0efd 0xf62f381b911ae) (w 0xd1400d840d0df9 0xf4421884290696 0x1c942e58bed05ae 0x1fa44cb803d0e42)) (q (w 0x1f7c2b884c90fb2 0xd0c481403d8006 0x1fa401e861b07a2 0x1f8c2f385710fb2) (w 0x149c01484db09c2 0x13a400787e70fde 0x3224288403d8052 0x1fc41bc86eb0c4e)))) (q (q (q (w 0x6e427089971206 0x2ed430f861b0efe 0x1f8c26487d90fd2 0x1dfc1e1815e8097) (w 0xf42748bb50096 0xa426484db0fc6 0x3c3f385e70ae2 0xaa467687e6807b)) (q (w 0x85461f89b48097 0x292c3a640678bce 0x15c43ec83d111de 0x13840cf87e70bce) (w 0x12c01e82ab09d2 0x19c2938029001e 0x1f9c2b8804b007a 0x1a2c311403d801e))) (q (q (w 0xaac47786cd0fe2 0x1f9c2f9803d0fda 0x17c3f1404b801e 0xf3c1a2404b8096) (w 0x213415e40b185ae 0x144411e8540817b 0x15b434d865508a2 0x17c3f186ed0c46)) (q (w 0xcf401484c90b9a 0x17e007803d0fda 0x336a077c1550ee5 0xdfc206834b062a) (w 0x171c21884291572 0x3de2b989690842 0xe842ac80450691 0x117c67785f1074a))))) (q (q (q (q (w 0x1da438b80f70922 0xa0c33781a30e42 0x242a022c57304ea 0x334207bc68d054e) (w 0x3dc5678ccf0756 0x331c0bb88bf0922 0x12c02f87f1008a 0x1fa401e89190fde)) (q (w 0x149c00187df0fb2 0xf600787e70052 0x13241fc81550a25 0x12543c984870fc6) (w 0xa2022c0030fbe 0xa543ab404b89d2 0x1d8c57985c10096 0x1fa402287ed0bce))) (q (q (w 0xf43ee80290fb2 0x3c3f380030fbe 0x13a41b340458d1a 0xaac392804b89c2) (w 0x179c6728af304b6 0x1abc0df87d90fd2 0x1eca02fc9690d1a 0xeb4315877f03ea)) (q (w 0x1f8c47783f90bca 0x1dcc26484db054e 0x16dc02f87ed0b26 0x1a3402286af12d2) (w 0xf43ee80290d4a 0xc72022c00f0fce 0x1b340d186330e6e 0x1bb45ae405f9582)))) (q (q (q (w 0x19c6c4874c81ef 0x179c153802100be 0x13a43f180f70fda 0x1143f884db09c2) (w 0x132429387d90fd2 0x3c3f384430052 0x20ca010c03d0fba 0xfe4289813f01de)) (q (w 0x132426d87e301ee 0x840078b3b0052 0x866cb803d0fba 0xd6c1af84610ef1) (w 0x19643238549005e 0xafa017c2f70836 0x1f8c0a888d71426 0xfcc20f877f0892))) (q (q (w 0x243a01ec7ed0786 0x30a022c5d90ca2 0x2bb402286f50012 0xbdc32c83230ef2) (w 0xbc2c9803d0fda 0x191c48c87ef0f62 0x1fcc33d86550836 0x132400787e70042)) (q (w 0x164c01e8bb10052 0x13243d882f7005e 0x19543f9867b0052 0x8448c87ef0836) (w 0xb42017c00f0fce 0x1ec420e802f113e 0x132408980290992 0x184c567402f8052)))))) (q (q (q (q (q (w 0x5dc2d181bd100a 0xbd46a989991abe 0x149c3ec87e904fe 0x1f7c48c87f1090e) (w 0xe0a01ec7dd0006 0x1f643f484cf0292 0xc3ef87f1090e 0xc5400d80d2808b)) (q (w 0x11fc1a58431081a 0xb5c40283cf0162 0x1f1200dc48706c2 0x6c022805f87ae) (w 0x121c3f78573007a 0xa43ec87f11232 0xbc3ee800f0fce 0x1fb200dc0030fbe))) (q (q (w 0x6c3ee8bd700be 0xf601087f3005e 0x1b7c14e80a5121d 0x11e42428c430bca) (w 0x1fb451683d7007a 0x6c3528bd70d32 0x132429387d90fd2 0x1fcc33d800f0052)) (q (w 0x1f7c01787dd0042 0x6e01484d90006 0x28c3f8886f0d5d 0x843f9801b0fc6) (w 0x109c4b9890e807b 0x339c31d8633007a 0x3c3f385730aa6 0x28c3f8802f0fba)))) (q (q (q (w 0x843f9801b0fc6 0xe941d580030fbe 0x1b9405740458052 0x1f8c01087f3001e) (w 0x2743f1405f8036 0x1f9c01087f30036 0x119401e400f801e 0x1fb40b4810308be)) (q (w 0x1fbc022800f0dce 0x1f8c05187f100be 0x1fcc01787dd0036 0x1f643f484430042) (w 0x3e01480030fbe 0x1f8401480251a05 0x3e00187df001e 0x365a00dc0dd0fc1))) (q (q (w 0x9f4199400f801e 0x1f7c08387928043 0x4fc05c40298006 0x17a4371829d057a) (w 0xc3ef80250fc2 0x1fcc1538c0a805f 0x12c425081db005e 0x1fbc01487f1001e)) (q (w 0x1f5a017c793049a 0x9f4487403d9802 0x22fa017c793005e 0x1fc4007847710de) (w 0x116017800f096a 0x17ac2e0886f01c1 0x1dfc2248bb5142a 0x11dc53887d90fd2))))) (q (q (q (q (w 0xc3ef8169001e 0x27607d87a080bf 0x1fc43f3805f0856 0xb2c290839d096a) (w 0x1fb43f784f10662 0x2e437286e71152 0x3c25984a303b6 0x1f8402287f302aa)) (q (w 0x17e3ee802f01ba 0x159427181eb0781 0xcbc2d7860706ca 0x1b9c287805f0a46) (w 0x1fcc33d80b90dca 0x1f8427880450662 0x128c0ed815501ba 0xbe007802f0966))) (q (q (w 0x33e2022c5f311dd 0xf142e3850303f2 0x1c5437d87010ed2 0x354c2b381730e1e) (w 0x1a4417a8d5f100a 0x149c0c686350d1e 0x17e44280d104fe 0x17c051c637050d)) (q (w 0x1fa402fc27f031a 0x11dc00187df0fb2 0xbc3f187dd001e 0x11dc3e240a5921e) (w 0x1f7c0678020815f 0xf5c05740218006 0x12f40ed88030fda 0x243c01087930952)))) (q (q (q (w 0xbc3f1800f08ee 0xe6c3f087f10fba 0x8600187df014a 0x843f9802f0111) (w 0x33c0b58c2a8043 0xe541c7890f0a96 0x1f1c2c88659097e 0x9943c987df01f6)) (q (w 0xc00784c10cce 0x14c3f986f90992 0x53c00184ff0fbe 0x2112017c7d70f26) (w 0x7da052c00f08ee 0x1dfa057c3a104fe 0x200c3f683dd0766 0x1fc425484bd03b6))) (q (q (w 0x1f5c3ec87b1015e 0x3c23b850b0a0a 0xbc05280210292 0x1f5c26f80530fe6) (w 0xbc2a687e0805f 0x1d42017c00f08ee 0x1fbc33185971436 0xc3ef839b004a)) (q (w 0x14e01787e30042 0x3c25984a303b5 0x1fc2052c02f0fc6 0xbdc5d840298052) (w 0xf8c22c80f50a42 0x128401681db015f 0x23c400787b10962 0x14c3f0802f0fc6))))))) (q (q (q (q (q (q (w 0x2ba014c0290042 0x12cc25180a50ef2 0x14c3f088f10052 0x3c010802f0fc6) (w 0x1a1c3d0400f8f62 0x11641a7829701f6 0x128c0ed877907c6 0x3c00187b10966)) (q (w 0xc94028402182aa 0x1fb437687f1054e 0x1fbc6ba8a5f1532 0x13b40ed83791232) (w 0xc241a885130992 0x147c3cc8b6b0fb2 0xa63f3800f0fca 0x1fcc01489dd0fad))) (q (q (w 0x4342908bb90596 0x5545a0809700fa 0x1efc3f840298042 0x1a4103402f8dda) (w 0x1fc432386c304de 0x1fb42d082e311c6 0xde41ab8391005e 0x2fe42b386870992)) (q (w 0xabc062890f0fe6 0x282c57384530b0e 0x3e403981cd11e6 0xa400380410656) (w 0x1fa40aa80210f32 0x1f9400187df0fb2 0xa60448021801e 0x28ec5728d53166d)))) (q (q (q (w 0x5242dc848715c2 0x14f403c81da805f 0xcdc264877f0d6e 0x2c3c3f687b10a0a) (w 0x27403e40418652 0x1840c78d2680a3 0x243c323865d04ae 0x148435b80f91072)) (q (w 0x1fcc01787f100a2 0x1fa43f68b2f0052 0x3c3f287d90f62 0x1f7c01087e30fde) (w 0x592029cbb90006 0x13e432c84fb07e2 0x21945878d13153e 0x1bc030c5890652))) (q (q (w 0x1f8c3ec87e900a6 0xad457340538042 0x1be007800308ae 0xc2446586150fa5) (w 0x1f9c3f2805100de 0x1fbc01087e31aea 0x1fb401487f30cf6 0x1ce029800f0b42)) (q (w 0x1c241958b410441 0x5ac3bf808306b6 0xc1c5ab831705aa 0x843f1800f0fca) (w 0x107438240798fde 0x144037832b0a42 0x1f9c03c80730992 0x1fcc33d87ef1aea))))) (q (q (q (q (w 0x3c2d087ed0052 0x2fda029c90f00a6 0x121c13f8d531ac2 0x2edc08a852080df) (w 0x2582039c67b09ee 0xfc42e9891d0c06 0x14403981db00f3 0x1fc437086991006)) (q (w 0x19ec029890f00de 0x1f7c3d880290fe6 0x1f8c00787e50006 0x332a014c9190042) (w 0x260c18b829f09b2 0x142c23c8d15157a 0x1f643f68b2f07ba 0xc3ef800f0fca))) (q (q (w 0x1ffc39b87f480a3 0x121426487f10e3a 0x1fa42858509090e 0x1f7c54784430fb2) (w 0x3c3f2851f0006 0x1dac209831c80a7 0x158c039c71d0e6e 0x2af45288a8f00a6)) (q (w 0x1843f38d750a3e 0x6dc3f980510c26 0x54c3bf89190fde 0x1f643f48029027e) (w 0x3c3f280030fbe 0x843f1833d0886 0x2af452880728053 0x147c2858563079a)))) (q (q (q (w 0x1fcc03087e71aea 0x1f7c3ec87e9036e 0x110c00787e50006 0x1466cb8613067a) (w 0x16843ba8323052d 0xf0c01780410fe2 0x6dc59787f30a16 0x1fa40a489190fde)) (q (w 0x1f9400187df0fb2 0x11dc01087e3001e 0xf7a017c7ed0052 0x142c2b18b0b14a2) (w 0x1f7c3ec87e91aea 0x1f943f3851f0006 0x1843f94041801e 0x52402881b70082))) (q (q (w 0x184c19e87d90fd2 0xbc020c9190fde 0x843f1802908ee 0x14f42d08aea8043) (w 0xc8c1b4800f0006 0x12d44d387f08053 0xbe00787e508ee 0x1460078b2f1b2d)) (q (w 0x1c846668731121d 0xd140348b49008e 0xf1c6738cd10696 0x1f742bb87470bda) (w 0xc3ef800f0fca 0x1b2a029c7e90fb2 0x332c3498ad508be 0x334430d861f03f2)))))) (q (q (q (q (q (w 0x2c44064870280c3 0x2d34299801d0626 0x1cf42ad87110a3a 0x1f9c190867f0e6e) (w 0xc2403085e50bce 0x1fa41a58345008e 0x110c00187df0fb2 0x7600787e50aee)) (q (w 0x1a448182a71249 0xbc0af84c91532 0xf441ed87e30efe 0x14c00e83c307ae) (w 0x16943a387d90fd2 0x1f7400186130d0a 0x7600787e50042 0x16f429c816d121d))) (q (q (w 0x15dc0018747003a 0x3c3f280210fba 0x339c5ff806a803b 0x1cc400287430e0e) (w 0xae430f40058192 0xc4c51f83a715fe 0x142bb83d7068a 0xbe2dd8577149a)) (q (w 0xe042f48acd0d81 0xba029c4b50dc6 0x15dc1eb8345008e 0x18606882e4805f) (w 0x14c3f18a3d005e 0x16dc2dc87f1121e 0x1d1c3ec87b10fd2 0x1f742bb80030fbe)))) (q (q (q (w 0x1fcc00787e50042 0x11c0024053803a 0x293451e8485068a 0x13cc066400587ae) (w 0x167c3f880050fc6 0x1fcc3ec87b10fd2 0x73c3f38399003a 0x18e46668023018a)) (q (w 0x1d1c02985390a66 0x1f742bb80030fbe 0x243c00787e50042 0x247430740059b2e) (w 0x1b843d8896d11a6 0x7600287ed1006 0x143f687b112d9 0x22cc2ea844080a7))) (q (q (w 0x249c08b86c1149e 0x24740ed84a909ee 0x200c00e864700a6 0x19ec00287ed0dc2) (w 0x1c04673882e803b 0xa0c01181710e1e 0x2fdc582843105c2 0x743f8848700de)) (q (w 0x24643f78daf149a 0x1f943a387d90fd2 0x1f7c01087dd001e 0x89c580401d8006) (w 0x293421883670046 0x36bc2e185c505c2 0x1fbc4b488bf09ae 0x1fa43f88919090e))))) (q (q (q (q (w 0x3c3f287470fb2 0x14e00187df0fba 0xb82035c1bf0375 0x18cc4164073995e) (w 0x22629c853714f6 0x18e44168a7b0a65 0x224113842d0c6a 0x1ac4878073090a)) (q (w 0xc82035ca4d0d4a 0x14cc39b863306c6 0x121453d871d039e 0x1724398876480e7) (w 0x18cc1a28533061e 0x1214039882d078a 0x29ec2b187c080e7 0x5b4039896509ae))) (q (q (w 0x1f643f48a3f0f76 0x3c3f28a4d0886 0x1ac48780030fbe 0x1f943a387d91b5e) (w 0x1f7c3ee8005001e 0x1fcc02986a50006 0x766cb8021003a 0x554029c5811101)) (q (w 0x365a035c7f10dda 0x29ea039c00f1b5e 0x28fc216827f0816 0x10944cc8a7a8113) (w 0x118c53d409d8816 0x2742148aa70c7e 0x6f40448227044a 0x894212863e8113)))) (q (q (q (w 0x28fc4cd85290d4e 0x1f7c13f8aa90f76 0x3c3f280030e8e 0x1ac487802100e6) (w 0x743f180050fda 0x153200dc01b000b 0xe6c00d87e3090e 0xc3ef80050fc2)) (q (w 0x1fbc61c8252800b 0xac2218095004a 0xc3ef839b092a 0x1ac200dc0050f26) (w 0x24ca00ec5b90ee6 0x243a010c42f0c7a 0x4fc00287931082 0xae00d87e100a6))) (q (q (w 0x1f7c01588550fe1 0xae00287930006 0x21400d80970fc1 0x21943f38d750a3e) (w 0x1f9401587f309e6 0x1fbc00d87e1001e 0x464487402b9232 0x1d1c002879300a7)) (q (w 0xc3ef800f0fca 0x11fc53d402b8056 0xf3c1708a4d037a 0x1cc1cc850b078a) (w 0x1f943ec87dd0e8e 0xc3ef8489001e 0x1ae0028793029e 0x122400d80410fc1)))))))) (q (q (q (q (q (q (q (w 0x143c980030fbe 0x1ae309804180d6 0x184c01580410fc5 0x1dcc4e387f28057) (w 0x1f7c37686e70fe2 0xac00287930006 0xac03587e28057 0xc243fb89648057)) (q (w 0x16841af8cb905aa 0x1f9400187df0fce 0x24641e187ed001e 0x106041802b00a2) (w 0x132402083290079 0xf743ee877f162e 0x12240a7850b07ae 0x143c980030fbe))) (q (q (w 0xac3f6801b0fc2 0x179c1d28302807b 0x2ccc3d2825514be 0x3c3f287e90a3e) (w 0xac02887ed0036 0x2162020c9190fde 0x2594455827303f2 0x20cc651842915aa)) (q (w 0x107c2be82d5054e 0x1f6402087e71896 0xc3ef800f0fca 0xcf43f680050f26) (w 0x6c3f0803d0fc6 0x1e4c0a0802b00a2 0x743f84051800a 0x1fb4002800f0fca)))) (q (q (q (w 0xed4014401d8056 0xac48c801b0fc2 0x107c29d85108053 0xe04371810b0052) (w 0x1443f984f3003a 0x1f8401e87e30fda 0x7a00ec02b0036 0x7e27986e30216)) (q (w 0x312c0a580410fcd 0xcf41fd841f0efe 0x12543f8801f0fe6 0x143c980030fbe) (w 0xf43f1801d08ee 0xa600d87e10056 0x143c984491945 0x5643f9802b0fda))) (q (q (w 0x12543f8801f0a26 0x143c980030fbe 0xf43f1801d08ee 0xa400d87e10056) (w 0x2f464f86d08053 0x2a640348141054e 0x7c3f980290992 0x120424a84930fe2)) (q (w 0x1f643f4801d08ee 0x143c980030fbe 0xac3f6801b0fc2 0x14a00dc03d0fc6) (w 0x143c9801b0e8e 0xc3ef800f0fca 0x16258891a8007 0x3e5d380bf0ebd))))) (q (q (q (q (w 0x1afa00dc3b50b19 0x100a00ec6bd14a6 0x22ba014c37106da 0xa015c5e7136a) (w 0xf6291866d1a96 0x8a2020c5950005 0x1cc40b983191a3a 0x212a028c71301a2)) (q (w 0xa029c8f9110e 0x48c0014069830e 0x27b4436406b89e6 0x19e453b896910b6) (w 0x2b7c40a40738cfe 0x21643d824b0107 0x21ec33f86810c91 0x181c23782fc812b))) (q (q (w 0x205204bc97d1482 0x25c134809d9356 0xa3413182610cbe 0x1acc04a808d035a) (w 0xdf443d800b0d72 0x148c2c285450f06 0x2143338ba50062 0x16bc0d3409782f2)) (q (w 0x29609781170182 0xb9c42382190899 0x148c3ed818712ce 0x20c441440af8b0a) (w 0x204c09880a5027e 0x1a74057809d1046 0x11dc003800b011a 0xec2fc878306fa)))) (q (q (q (w 0x21ec2918d730b0a 0x199c5d280370062 0x29604b808502f2 0x192c33c86f30d7d) (w 0x199c3c18097014a 0x148c1268477010a 0x1ca042c4ff02f2 0x323416a808510f6)) (q (w 0x161432085450b6e 0x1ce04a81790a46 0x101c4df828d0255 0x4fc21884291b4a) (w 0x208c40983d70a16 0x23434e80af102a 0xec16a8031006e 0xdf43c18d73174a))) (q (q (w 0x2c2c285230cce 0x2140bc887b000e 0x161417a400b80e6 0x92c413887b102a) (w 0x205a005c90f0016 0xc640c8815004a 0xa01bc329024d 0x33c010403b8102)) (q (w 0x1ce2c580028043 0xa040c59d0005 0x23640b80858496 0xa038c0710005) (w 0x155446740958312 0x2960c28002812f 0x2be40c83370f01 0x266432684e5088d)))))) (q (q (q (q (q (w 0x204a058c6af0d62 0x25a05ec81b0066 0x34e204bc4431772 0x2fe00c82cd059e) (w 0x30636b82711399 0x10545c680b50ef1 0xe543b040b58656 0x8c10640c388d2)) (q (w 0x1637680048047 0x2d8c6b3821d0ed9 0x148c0488a051222 0x28643eb86790cce) (w 0x2c3db85671146 0x228c50c87d70896 0x240c2f28d9c8017 0x141426484cf0dbe))) (q (q (w 0x24628583cb07aa 0x32640b80490c91 0x33627b84f9034d 0x32dc4818a451619) (w 0x243c067c14904f6 0xadc048848508f2 0x207c14f82a3101e 0x208c0a4867b0d32)) (q (w 0x3242f488190016 0x31a005c94f053a 0x2fa048c4bd0952 0x67400140bf810e) (w 0x34e0bb889681a3 0x4405fc0bf0005 0xdbc1b583750ea6 0x15e02b809a81bb)))) (q (q (q (w 0xe8a04dc3f9083d 0x8dc0c140e189e6 0x3de2d6823481df 0x1bfa07ec6790e71) (w 0x19ac36e40ff8cf6 0x40e25984008203 0x1c22083c4f90a79 0x29841cd407580ea)) (q (w 0x42e33381ca8213 0x16a087c0110d6d 0x169c667405b8cfa 0x45632081248227) (w 0xa08bc6e10385 0x1614001411b8412 0x47e2cc8002823b 0xa090c58f0005))) (q (q (w 0x81400141238416 0x49e0cb8002824b 0xa043c0870005 0x1dc001407b80f6) (w 0x4ae0bc800280ef 0xa097c1990005 0x11ec52440038336 0x4d6043835a8263)) (q (w 0x17ec00882cf0ab5 0x1cc3ae82d30032 0x19b42a541398032 0xe840bb8472828f) (w 0x536282814b8a16 0x6c20a8c3f915ad 0x4320abc11b024a 0xbdc16f415b810e))))) (q (q (q (q (w 0x2041ae415f8256 0x15ec421416f810e 0xb442e7805510ce 0x10642a1803908c2) (w 0x58c17c84370cb2 0xebc0d785670cda 0xe625582f90cda 0x29a02ac8b70e45)) (q (w 0x1512027c0ab009e 0x29e3368523023a 0x144a055c27b19b9 0x1cbc5af416393f2) (w 0x2c3c25380e682e3 0x1512073c7d502e2 0x5ce21d86b50cb2 0x27c40628991121d))) (q (q (w 0x2542af41758a62 0x4ac4af4177865a 0x236a0bcc11d0a46 0x4da0bec2ef0b26) (w 0x4de61888a10276 0x14d2022c2a50089 0x8c209dc5c502da 0x35e4434416d8762)) (q (w 0x19ec27b84a91166 0x357438d8b4a82ff 0x1f1a0c1c51f0a4a 0x5da0c2c4f70836) (w 0x18ba0bbc0810bf6 0xf820c3c6010f96 0x72052c073014a 0x7615888e704c2)))) (q (q (q (w 0x23643fe8b6f0d75 0x5c35d4189883a 0x1284009c00d0026 0x30bc61640178962) (w 0x194c0ab85430dde 0x4447f8b2704ce 0x63602086670b9a 0x18a20c7c4f1145d)) (q (w 0x294092851d1656 0x2f72092c0730bfe 0x144400688b30716 0x17a408787c70b02) (w 0x3f400b88690c8e 0x3627980110cf6 0x1e00380770f69 0x1a6460781890039))) (q (q (w 0xefc3d687cb03e2 0x13cc1508381002e 0x17a4008801f005a 0x7e1f48784802f) (w 0x19ec27981c11789 0x1f0c47886ba80ef 0xbc410b84c481fb 0x5bc04388e9179e)) (q (w 0xfe433d84f30102 0x20420c4c1550596 0x25dc03f41918afe 0x1da03fc5fb0ce2) (w 0x10540f386db0772 0x175c316419789e6 0xe34050419987ea 0x301446b81f50152))))))) (q (q (q (q (q (q (w 0x2654403419b8bca 0x221c4a2873f0992 0x6760a4819314a2 0x30543c0803b0336) (w 0x204c40a882307ae 0x20ec33d817b1032 0x1a1437a86670d32 0x2740a187968337)) (q (w 0x27640c88131046 0xc1c030802f0695 0x66c4c583d71036 0x206440988151046) (w 0x1aea017c83b02f6 0x672030c07100f6 0x2740a987811a1a 0x2054411881d005e))) (q (q (w 0x1a640bd88191026 0x19ec5e686850dea 0x322017c0851076 0x1bd40178071810a) (w 0x201a017c90f0d0a 0x132439f8a4f053a 0x221c4a2819314a2 0x204c40a88230292)) (q (w 0x21441d8bcd005e 0x206a017c071151a 0x208c04180e500be 0x2144098815104e) (w 0xbe41d802f179a 0x144389863b067d 0x16a44818721061a 0x243c0178a8c80a3)))) (q (q (q (w 0x20540368816805f 0x1c6374836680bf 0x19545c98b1308a1 0x27633d86d90db6) (w 0x206c4c58a4d0305 0x20743cb809117ae 0x204c0c986a50c26 0x2465e68803010a)) (q (w 0xb745a68a8f0111 0x1ca442f851f0a4a 0x210c34a8193027a 0x184c04880c910c2) (w 0x25bc0368bcd0022 0x9fc243814c8113 0x243c5e6808914ee 0xea2017c149005e))) (q (q (w 0xbe0178089810a 0x2052048c0f71125 0x2a3401780e5810a 0xaf407d88ba805f) (w 0x2e414e83bb027e 0x134c2f483811202 0x19ec27980110dc6 0xeec07d801c8173)) (q (w 0xe0405c81150c1a 0x1b8c34c84d30bd2 0xc200ec4f314ee 0x13fc00e80b98e32) (w 0x14200ec02f004a 0x25fc0da81f9155a 0x9fc67f8027179a 0x9e0bd882302d2))))) (q (q (q (q (w 0x11dc09585f700e9 0x69c198823b0d76 0x1e02028c1550206 0x1440428027028a) (w 0xb2c07f84f304fe 0x1aa440d40278a4e 0x207401380519046 0x30e413f8915010a)) (q (w 0x21402f402782f6 0x5ec07b802700eb 0x204a00ec01d005e 0x243c00e8027810a) (w 0x23c04c81a6803b 0x69a027c04f0152 0x23e02783f707d6 0x265a00ec01d01c9))) (q (q (w 0x18e4207829b061a 0x76409b829f0c6a 0x185c61b40998622 0x18d431c8cb30536) (w 0x4a04cc1370132 0x209c56180ff01d6 0x74042867b09e6 0xbc012808d005e)) (q (w 0x55414780128153 0x13cc37380ff003e 0x1dec14e8246803f 0x1b9c557801f013a) (w 0x7461c84f30d4a 0x13fc05c80a9005e 0x394487802f004a 0xb040058082803b)))) (q (q (q (w 0x1e0405781ff1a2a 0x208c40c813f02a6 0x1e041e1804e803f 0x114c26489830a12) (w 0x1f406b80bf11d2 0x208c008815b0b22 0x2c160402f8292 0x13e0a481ff1a2a)) (q (w 0x142402b84c914e5 0xf0c1f380a1000e 0x3d405f8a630116 0x21c008802f01f2) (w 0x2c15f40078292 0x1e0400381f50582 0x25bc3cb8149009e 0xbd2003c6991046))) (q (q (w 0x209c6a98971023e 0x1e5c00f80070106 0x206a003c81912de 0x4a005c06f05ea) (w 0x1b84401817f00f2 0x20400588270d32 0x20644b78797000e 0x21433d8011003a)) (q (w 0x7e1e58b0c800f 0xa7c06780710581 0x7c39f88070546 0x7e5288bcd14ca) (w 0x57a00bc6e3002d 0x47c0b0802f81be 0x21c3cb805111e2 0x29dc61c827f010a)))))) (q (q (q (q (q (w 0x1e5a027c2cb002e 0x55408c8779030a 0x14640b782d5071e 0x2043738bcf16ba) (w 0x13cc008804f07f2 0xbc119404f810e 0x24c4788c3901ba 0x4419e80170aa2)) (q (w 0x5e2b382cb010e 0x14640b7802d0311 0x5c1fc86e716ba 0x1c2798011009e) (w 0x7a003c0e5003a 0x7e43180178292 0x2174016c86700da 0xbd41cd402f80da))) (q (q (w 0x2232027c87510ce 0x15bc43880ef05ea 0xbc2b38551009e 0x29dc09e8728805f) (w 0x217c3cf881705ea 0x121c0a540518022 0x2f34028839b0212 0x217a028c14912de)) (q (w 0x9fc1cd8a770e52 0x204028405784de 0x21f2028c56b00ae 0x3bc446806f05ea) (w 0x20403a8a8d00a2 0xbe003801d005e 0x144408884770041 0xb1416a80e102aa)))) (q (q (q (w 0x21c0b78bcf02fa 0x9437383f90d0a 0x15bc2b5886710be 0x178c01280750ace) (w 0x394003801d005e 0x763938200800f 0x2062003c007121d 0x5e40f8823002e)) (q (w 0x15742b0833503e5 0x112c02f402f80b2 0xbd41cd801e80a3 0x21400b401f809e) (w 0xb6036802c802f 0x164432382fd0a91 0x24342a3404f917a 0x18743c083c30b6e))) (q (q (w 0x4140fa8bb50c3e 0x148c2ae80d10bca 0x3202bc12b023a 0x7bc050400d8dc6) (w 0xb7c0098029024e 0x71406f80090a26 0x29dc61c879702aa 0xbc165806100ae)) (q (w 0x13cc087812b009e 0x19e408e85230b5e 0x5c4098007001a 0x206a014c8230896) (w 0x30f40068a770f16 0x5c00380291046 0x25a006c08500a2 0x484043813505ee))))) (q (q (q (q (w 0x5e0ca80950652 0x2c3c0838917034d 0xa61948121010e 0x7a017c007001a) (w 0x3454680070242 0x2864016401f805e 0x2140178a8d003e 0x107402e82d0803f)) (q (w 0xca401b8a0d0ece 0x214018402d9896 0x48401684ff005f 0x7c0088007001a) (w 0x7e0858bd6801b 0x1cc41382f51031 0x3400f8c9700d2 0x304009402d800e))) (q (q (w 0x1a6440186e10166 0x19e440c88270292 0x21400380730bf6 0x262c041899a806f) (w 0x13e04286a51032 0x34016803704fe 0x34dc08b8808805b 0xde2fd86790dc2)) (q (w 0x59404b8b0f02cd 0x1fec0bb8073010e 0x2a7c32c83290bf6 0xb6003800d005a) (w 0xfb4061864501e1 0x1e24091862f0c52 0xb742bc812517fe 0x252c00f84c910be)))) (q (q (q (w 0x217442186e1172e 0x17ec33c839b14ee 0xbd200fc00700e6 0x9fc003804f00e6) (w 0xb40068a8d003e 0x1a40f18036803f 0xe6c53b881700e6 0x2a01bc0070022)) (q (w 0xdc5468073010a 0xb40068007003e 0x16bc1fa80128017 0x13cc5b2865300fe) (w 0x66200fc28b0dce 0x1b5402d80e10236 0x19e4034855d0ca6 0x205c37380730bf6))) (q (q (w 0x1cc005801f004a 0x243c0088007001a 0x122c038400b81ca 0xb0414f845f09b2) (w 0xf5c5e389450a16 0x5043e8400d8292 0xb634b8052803f 0x4a01bc29f00a5)) (q (w 0x17ec373828b0322 0x2d6c07a86ba809f 0x11dc028c4551706 0xf5c4a2850b0992) (w 0x208c40c88130292 0x1a1437a8669082a 0x142029c00b0cf6 0x251423b84c9022a))))))))) (q (q (q (q (q (q (q (w 0x2c20a867b0a16 0x2064409814907ae 0x79a028c0531046 0x19ec5c680cd016a) (w 0x9fc0ba40538022 0x208c05e882700af 0xcc2a88053121e 0x2140058051067a)) (q (w 0x14e5ef800a80a3 0x200c44884a50025 0xda02cc67b10ae 0xaf440981d50d2e) (w 0x9fc407897f036a 0x24441380378292 0x144008805b80b2 0xa1401f405d8016))) (q (q (w 0x206402e890e807f 0x1aec163881a80bb 0x208c0ba82cb118e 0x9fc00884150382) (w 0xee45f388270016 0x2f7c33d800b03ce 0x105403b817b0016 0x17e028890f0016)) (q (w 0x2c02f801500a1 0x2dec25b8b5a80bf 0x17c3348415021e 0x9fc00640618016) (w 0x208c407883b104e 0x17c3a588191026 0xfa006c0610016 0x233440d403f829e)))) (q (q (q (w 0x10e416a882712e2 0x38c0bc81a7093e 0x70428b810f05f6 0x3402f84150e8a) (w 0x2dc35d40618016 0x30f401c8179034e 0x340e0874500c2 0x17c3a584150886)) (q (w 0xb2006c0110016 0x2f7c006402d836a 0x1de2006c90f0016 0x5c407388e9123e) (w 0x207201cc0110faa 0xaf414e86af120a 0x1e5c24782890292 0xc2401c88271032))) (q (q (w 0x105433d805d08a2 0x44005800d00b2 0xa7c151802c8073 0x9fc016c149178e) (w 0x17e407883b1026 0x2c3a5805b0019 0x243c01c88190022 0x1740198c5c8073)) (q (w 0x28aa02dc00b0072 0x115407a86bb02f2 0x1d2c20a867b0a56 0x14c01c805b0016) (w 0x10447385b48073 0x1a840ab818702da 0x65c3008a310daa 0x5402c841500ee))))) (q (q (q (q (w 0x44373867b03ce 0x14e008806a8083 0xe40298bdf0081 0x1cd2006c00b001a) (w 0x5244d740398e16 0x2c40c882710ae 0x13dc00984f30992 0x1aea020c00d09f2)) (q (w 0x214020405381c6 0x10402f88188083 0x21400684f3067a 0x36409c4041921e) (w 0x213c3348b7916b6 0x19ec36380290a56 0x29141004029882a 0xa8c44a87250e4e))) (q (q (w 0x6d467a82c1057a 0x3dc098827f155a 0x141428484770052 0x13cc264800b00a2) (w 0x13e427b801306f2 0xa65e68041001a 0x146040808711b9 0x4c0288041004d)) (q (w 0x2c00684f909ee 0xa648781490052 0xa400684f31519 0x6da014c31b001b) (w 0x1665e680419076 0x13c43d340298052 0x440d8405b89da 0x17e008896080bb)))) (q (q (q (w 0x1fa030c011049d 0xc8c0b740118022 0x13c40b1406987ca 0x4a035c67f065e) (w 0x13c402d806f8956 0x94401a812c80b7 0x6435a82ff028e 0x14a00cc66d01b6)) (q (w 0x1254010403581b2 0x14e28082808043 0x3c230801b0025 0x6e3338523023a) (w 0x2a64154813304bd 0x1d634682770422 0x5ac40e80a71035 0x310411785b70b72))) (q (q (w 0x1a4c031407784fe 0xa9c6cd8a990d9e 0x205c006882880c7 0x1bb4085818c80f3) (w 0x1fe1e18c5080fb 0x14a041c0c9104d 0x27dc6188999013e 0x366c2b9806d0622)) (q (w 0x14e02986748117 0x1b418889b30456 0x357a049cd9b0ae6 0xc44011815d00a6) (w 0x2b46cd857300da 0x2565e6808b0126 0xf3c24582e90689 0x62c3c68444812f)))))) (q (q (q (q (q (w 0x1cd4188806d0226 0x26c56b406d8e4a 0x216a04ecc4b0137 0xe7c284409f8016) (w 0x28c5e440a189a2 0xdcc24f806e8147 0x1be04080330672 0x17c0c780050025)) (q (w 0x163768581096a 0x206202fcbcd036d 0x21c2b3881702a2 0x1d9c57340a7810a) (w 0x21d41948c4b002a 0x159c04380a710ce 0x540428a2a802b 0x56042881d1b36))) (q (q (w 0x2d92053c017102d 0x1df410e40a98022 0x17429580350d76 0x19b40bc803d082a) (w 0x19fc29180a50176 0x2f344a788c0807b 0x1e46cd805d801a 0x13b402d40a59b36)) (q (w 0x23202dc179021e 0x209a052c085014a 0xf6411803d00fa 0x29c04680a51032) (w 0x198200ac015010a 0x5440e407d8202 0x21c04e4015810a 0x159c5148d5110be)))) (q (q (q (w 0x2766cd85750c26 0x17e403080030219 0x366c00b84108007 0x54042809d011a) (w 0x186042881c802b 0x21c0a84015802a 0x21402e409d80e6 0x30cc413405d9b36)) (q (w 0xd620a852b006a 0x46409280050f2d 0x209c40a86ed05ba 0x27433f88131036) (w 0x21402e8035010a 0x366c042801500f2 0x2f3415388c0800b 0x21c090809a806b))) (q (q (w 0x27604288228137 0x2a34030808d000a 0xb8454a871e800b 0x312c04d40a5979a) (w 0x1ebc55e88ac8137 0x1cf439d80470f02 0x2674190834b150e 0x37c1e1816b0602)) (q (w 0x144c052807b0012 0x132427484e1021e 0x2054409898b00c6 0x1e5c5c78155096a) (w 0x2f34413881b17c2 0x21400a80351076 0x18404d80050c26 0x21403c4005811a))))) (q (q (q (q (w 0x1400acd9b0013 0x13d40544005951a 0x17401e404787d2 0x2340028085002e) (w 0x366c030808500f2 0x36946648118802f 0xa01ec7971176 0x7b40098335089e)) (q (w 0x55425a851300d6 0x199c00d800f007a 0x3440a8035104e 0x21433f811d1b36) (w 0x184c046805b0a46 0x540308005002e 0x29dc50d8003951a 0xbc6cd80030092))) (q (q (w 0x166cd80030886 0x1d3c008813f0181 0x17ec1b9801307ea 0x20a414586e70cf2) (w 0x366c04f8073010a 0x1404f8049013a 0x366c0018a8d004a 0x206c50c8056801b)) (q (w 0x184c6cd84430106 0x27c0068085001f 0x2a346cd8025000a 0x11c027400d8006) (w 0x47404288290dce 0x4fc0ac86308023 0x5650387808027 0x1a1408684dd00ca)))) (q (q (q (w 0xec00a40179b36 0x7fc079401580ca 0x60424b80548037 0x2ab41518d2b0162) (w 0x50460680cb036a 0x23a012c27f179a 0x1ccc0b98019025e 0x943cb84af0446)) (q (w 0x3b400a801b0f02 0x254416a8013002e 0x9fc03b80c50efa 0x207c05e844b1046) (w 0x148c08e85270106 0x2146cd866d0092 0xcc54680050022 0x160018443001a))) (q (q (w 0x110c002802f1b35 0x1540c040058006 0x160028060801b 0x146cd80590011) (w 0xdc04140098a9e 0x153c00280910886 0x2146cd80090092 0x75444a801c8023)) (q (w 0x34c0da82bd19ea 0x2d0c5568c5712fe 0x9fc009c14909aa 0x110c5e68083001e) (w 0x1242a780050122 0x440198d9b0012 0x8c1154009810a 0x261c40a40118452))))))) (q (q (q (q (q (w 0x21b4161854c802b 0x153c002800b10b6 0x2f340208d9b0012 0x14014854f000a) (w 0x2122004cd9b0a9e 0x2f344448005005a 0x132a002c27f0012 0x2ab462b88970142)) (q (w 0x147c09d84d50292 0xe406a400b979a 0x2b400080430492 0x4402980a28003) (w 0x25c0498001012a 0x65e683110116 0x25fc05080710341 0x2d0c5568c57112e))) (q (q (w 0x2c00084d50292 0x2f3401f827f0846 0x42b780128003 0x366c0248bcd0122) (w 0x146a000c00504fe 0x55425782d500fe 0x32005cd9b0cae 0x3a41488d2b053e)) (q (w 0x208c373800b0f2e 0x7740428bcd1052 0x5d461489b105b2 0xc4413f851f0276) (w 0x1db44158b688017 0xb5417f82f9068a 0x195c0aa84af0446 0x125c036400d8cda)))) (q (q (q (w 0x2ab40ea8999036a 0xa4404c81370282 0x1e5c13f8bcd003e 0xc44414881b001a) (w 0x366c02480910016 0x2a340448027010a 0x366c00480050002 0x1604280828003)) (q (w 0x682000cd9b0002 0x2ab462b897f0142 0x13540a48b430262 0x3c40f833d179a) (w 0x4a41ae400b8066 0x2a3403783f91056 0x208c04080510016 0x207462e8829001e))) (q (q (w 0xcc6cd80490012 0x140428001010e 0x20c50d808d1b36 0x604680851b36) (w 0x20a2002c0150061 0x366c0048001000e 0x1c0008004800f 0x2146cd80831b36)) (q (w 0x1d448587248003 0x2f3415388330096 0xa9c452827f0d1a 0x9fc14d88bf070a) (w 0x16001868d008a 0x1e6cd80290001 0x160428d818f0f35 0x2e40c88231a7a))))) (q (q (q (w 0x13428983c300cd 0xac0558cd10992 0x2c2f38b330f9e 0xa9c3cb84b502aa) (w 0x110c41d800317c2 0x1c41380011032 0x366c000844300f2 0x422180048007)) (q (w 0x1e400180f7000e 0xe6cd80010886 0x1602002c81f00bd 0x31c00288191a7a) (w 0x15bc043817d00d2 0x209c1d48c5d1146 0x40048d9b103a 0x1f43cb40058006))) (q (q (w 0xb5422a80210c96 0x2f3c27680f502de 0x206407e88f107f2 0x205406382f50836) (w 0x21c019817d00d2 0x41d48c5d1146 0xc2b38d9b0012 0x42218079000a)) (w 0x48780851b36 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h20 h27 h28 h32 h44 h58 h59 h64 h76 h79 h92 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4042,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1205 u20 20),Z2058,Z2840⟩,⟨⟨(R u76 Z184 76),Z4143,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u32 Z1514 32),Z2336,(R u121 Z3040 121)⟩,⟨(R Z564 u79 79),Z1759,Z2437,Z3325⟩,⟨Z936,(R u37 Z1910 37),Z2675,(R Z3902 u27 27)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4060 u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1288,Z2112,(R (R Z2885 u64 64) u184 184)⟩,⟨Z400,(R u32 Z1557 32),Z2358,(R u121 Z3144 121)⟩,⟨(R Z692 u142 142),Z1791,Z2511,Z3521⟩,⟨(R u21 Z1052 21),(R u37 Z1960 37),Z2695,Z3953⟩⟩,⟨⟨⟨Z88,Z4102,Z88,Z88⟩,Z1381,(R Z2169 u108 108),(R u121 Z2930 121)⟩,⟨(R u65 Z450 65),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2378,Z3208⟩,⟨(R u32 (R u15 Z780 15) 32),Z1821,Z2586,Z3663⟩,⟨(R u85 Z1103 85),Z2009,Z2768,Z3998⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4126,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1475 85),(R u37 Z2281 37),(R u121 Z2973 121)⟩,⟨(R u76 Z498 76),Z1728,(R u15 Z2398 15),Z3292⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1875 37),Z2644,Z3795⟩,⟨(R u85 Z1156 85),Z2035,Z2803,(R Z4024 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4047,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1221,(R u57 Z2067 57),Z2850⟩,⟨⟨Z258,Z4148,Z258,Z258⟩,Z1519,Z2342,(R Z3099 u108 108)⟩,⟨(R u92 (R u76 Z603 76) 92),Z1765,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3412⟩,⟨Z972,(R u101 Z1933 101),Z2679,Z3908⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4064 u27 27),(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2907⟩,⟨Z404,(R u15 Z1569 15),Z2365,Z3168⟩,⟨Z715,Z1799,Z2548,Z3551⟩,⟨(R u85 Z1062 85),(R u37 Z1971 37),(R u37 (R u21 Z2716 21) 37),Z3958⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4107,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 (R u76 Z1423 76) 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2934 121)⟩,⟨Z469,(R u37 (R u1 Z1677 1) 37),Z2382,Z3231⟩,⟨(R u32 (R u15 Z787 15) 32),(R (R Z1843 u44 44) u164 164),Z2591,Z3670⟩,⟨(R u85 Z1107 85),Z2018,Z2777,Z4007⟩⟩,⟨⟨⟨Z154,Z4130,Z154,Z154⟩,(R u85 Z1490 85),(R u101 Z2304 101),(R u121 Z2978 121)⟩,⟨Z504,Z1735,(R u15 Z2402 15),Z3301⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),Z2648,Z3817⟩,⟨(R u85 Z1166 85),Z2045,Z2812,(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4052 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1242 57),(R u57 Z2080 57),Z2856⟩,⟨⟨Z291,Z4155,Z291,Z291⟩,Z1545,Z2346,(R u57 Z3112 57)⟩,⟨(R u15 Z622 15),Z1773,(R Z2482 u108 108),Z3489⟩,⟨Z983,(R u101 Z1937 101),Z2684,Z3942⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4086,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z1325 92),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2911⟩,⟨(R u1 Z420 1),(R (R Z1600 u79 79) u96 96),Z2369,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z723,Z1809,Z2560,Z3637⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),(R u101 (R u85 Z2742 85) 101),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4113,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1435 92),(R Z2217 u108 108),(R u121 Z2938 121)⟩,⟨Z479,(R u101 (R u65 Z1703 65) 101),Z2387,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u32 Z797 32),Z1851,Z2600,Z3742⟩,⟨(R u85 Z1112 85),Z2023,Z2792,Z4014⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4134,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u32 Z1501 32),(R u101 Z2316 101),(R u121 Z2982 121)⟩,⟨(R u15 Z530 15),Z1751,Z2413,(R Z3312 u96 96)⟩,⟨(R Z904 u20 20),(R u101 Z1895 101),Z2653,Z3825⟩,⟨(R u85 Z1170 85),Z2049,Z2823,(R Z4032 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4056 u27 27),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1274 121),(R u121 Z2100 121),Z2869⟩,⟨⟨Z333,Z4163,Z333,Z333⟩,(R Z1549 u96 96),Z2351,(R u121 Z3132 121)⟩,⟨(R (R Z665 u69 69) u79 79),Z1784,(R Z2486 u108 108),Z3501⟩,⟨(R u92 Z1026 92),(R u101 Z1941 101),Z2689,Z3948⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4096,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1373 92),(R Z2165 u108 108),(R u57 Z2926 57)⟩,⟨(R u65 Z443 65),(R u32 Z1620 32),Z2373,Z3199⟩,⟨(R u15 Z736 15),Z1814,(R (R Z2567 u58 58) u178 178),Z3645⟩,⟨(R u21 Z1080 21),(R u101 Z1996 101),Z2764,Z3991⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4121,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1447,(R Z2221 u108 108),(R u121 Z2942 121)⟩,⟨(R u76 Z489 76),Z1724,(R u15 Z2391 15),Z3260⟩,⟨(R u76 Z821 76),Z1867,(R (R Z2619 u59 59) u179 179),Z3752⟩,⟨(R u21 Z1140 21),Z2029,Z2796,(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z180,Z4139,Z180,Z180⟩,Z1510,Z2330,(R u121 Z3036 121)⟩,⟨(R u76 Z547 76),Z1755,Z2425,Z3318⟩,⟨Z925,Z1905,Z2661,Z3871⟩,⟨(R u32 Z1191 32),Z2054,Z2832,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4043,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1214,Z2060,Z2841⟩,⟨⟨(R u76 Z185 76),Z4144,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u32 Z1515 32),Z2339,(R u121 Z3041 121)⟩,⟨(R u76 Z593 76),Z1760,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3327⟩,⟨(R (R Z957 u20 20) u27 27),(R u37 Z1911 37),Z2676,Z3905⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4061 u27 27),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1294,Z2117,Z2888⟩,⟨Z401,(R u32 (R u15 Z1561 15) 32),Z2359,(R u121 Z3150 121)⟩,⟨Z698,Z1796,(R u121 Z2516 121),Z3524⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),Z2698,Z3954⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4104,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1384,Z2170,(R u121 Z2931 121)⟩,⟨Z455,Z1659,Z2379,Z3209⟩,⟨(R u15 Z781 15),Z1824,Z2588,Z3665⟩,⟨(R u85 Z1104 85),Z2011,Z2770,Z4000⟩⟩,⟨⟨⟨Z139,Z4127,Z139,Z139⟩,(R u85 Z1478 85),(R u37 Z2284 37),(R u121 Z2974 121)⟩,⟨(R u76 Z500 76),Z1729,Z2399,Z3293⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1879 37),Z2645,Z3810⟩,⟨(R u85 Z1157 85),Z2042,Z2804,(R Z4025 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4048,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1227,(R u57 Z2070 57),Z2851⟩,⟨⟨Z284,Z4150,Z284,Z284⟩,Z1533,Z2343,Z3105⟩,⟨(R u92 (R u76 Z608 76) 92),Z1770,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3420⟩,⟨Z980,(R u101 Z1934 101),Z2680,Z3911⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4080,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2908⟩,⟨Z405,(R u15 Z1573 15),Z2366,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z718,Z1800,Z2553,Z3613⟩,⟨(R u85 Z1064 85),(R u37 Z1972 37),(R u37 (R u21 Z2719 21) 37),Z3959⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4108,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 (R u76 Z1428 76) 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2935 121)⟩,⟨Z476,(R u37 (R u1 Z1678 1) 37),Z2383,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u32 Z791 32),(R (R Z1844 u44 44) u164 164),Z2592,Z3689⟩,⟨(R u85 Z1108 85),Z2019,Z2778,Z4008⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4131,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u85 Z1493 85),(R u101 Z2310 101),(R u121 Z2979 121)⟩,⟨Z505,Z1737,Z2403,Z3302⟩,⟨Z883,(R u101 Z1890 101),Z2649,Z3820⟩,⟨(R u85 Z1167 85),Z2046,Z2813,(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4053 u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1245 57),Z2086,Z2859⟩,⟨⟨(R Z296 u69 69),Z4158,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1546,Z2347,(R u57 Z3117 57)⟩,⟨(R Z643 u5 5),Z1774,(R Z2483 u108 108),Z3491⟩,⟨Z988,(R u101 Z1938 101),Z2685,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4088,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1331,Z2150,(R u57 Z2923 57)⟩,⟨(R u65 Z434 65),(R (R Z1602 u79 79) u96 96),Z2370,Z3193⟩,⟨(R u15 Z728 15),Z1810,(R (R Z2562 u58 58) u178 178),Z3639⟩,⟨Z1076,(R u101 Z1986 101),(R u101 (R u85 Z2745 85) 101),Z3984⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4117,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 (R u76 Z1436 76) 92),(R Z2218 u108 108),(R u121 Z2939 121)⟩,⟨(R Z480 u12 12),(R u101 (R u65 Z1704 65) 101),Z2388,Z3247⟩,⟨(R u76 Z814 76),Z1857,(R (R Z2615 u59 59) u179 179),Z3743⟩,⟨(R u21 Z1130 21),Z2024,Z2793,Z4016⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4136,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u32 Z1503 32),(R u101 Z2320 101),(R u121 Z3026 121)⟩,⟨(R u76 Z541 76),Z1752,Z2414,(R Z3315 u96 96)⟩,⟨(R Z906 u20 20),(R u101 Z1896 101),Z2655,Z3854⟩,⟨(R u85 Z1171 85),Z2050,Z2824,(R Z4033 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4057 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1277 121),(R u121 Z2102 121),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4164,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R Z1552 u96 96),Z2353,(R u121 Z3137 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1785,(R Z2487 u108 108),Z3505⟩,⟨(R u92 Z1029 92),Z1957,Z2690,Z3949⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4098,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1375 92),(R Z2166 u108 108),(R u57 Z2927 57)⟩,⟨(R u65 Z446 65),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2374,Z3205⟩,⟨(R u15 Z743 15),Z1817,Z2568,Z3649⟩,⟨(R u21 Z1081 21),(R u101 Z1998 101),Z2765,Z3992⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4123,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1449 21),Z2222,(R u121 Z2943 121)⟩,⟨Z492,Z1725,(R u15 Z2392 15),Z3261⟩,⟨(R (R Z827 u79 79) u96 96),(R Z1868 u108 108),Z2641,Z3756⟩,⟨(R u21 Z1141 21),Z2030,Z2797,(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4140,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u32 Z1511 32),Z2332,(R u121 Z3037 121)⟩,⟨(R u76 Z548 76),Z1756,(R Z2430 u79 79),Z3319⟩,⟨Z927,(R u37 Z1906 37),Z2664,Z3896⟩,⟨(R u32 Z1196 32),Z2055,Z2837,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4044,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1215,Z2061,Z2842⟩,⟨⟨Z186,Z4146,Z186,Z186⟩,(R u32 Z1516 32),Z2340,Z3052⟩,⟨(R u92 (R u76 Z597 76) 92),Z1761,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3328⟩,⟨Z969,(R u37 Z1913 37),Z2677,Z3906⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4062 u27 27),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1296,Z2124,Z2893⟩,⟨Z402,(R u32 Z1562 32),Z2361,Z3158⟩,⟨Z700,Z1797,Z2537,Z3525⟩,⟨(R u85 Z1060 85),(R u37 Z1969 37),Z2699,Z3955⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4105,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1393,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2932 121)⟩,⟨Z459,(R u37 (R u1 Z1666 1) 37),Z2380,Z3210⟩,⟨(R u32 (R u15 Z785 15) 32),(R (R Z1839 u44 44) u164 164),Z2589,Z3666⟩,⟨(R u85 Z1105 85),Z2016,Z2771,Z4002⟩⟩,⟨⟨⟨Z141,Z4128,Z141,Z141⟩,(R u85 Z1481 85),(R u37 Z2290 37),(R u121 Z2975 121)⟩,⟨(R u76 Z501 76),Z1732,(R u15 Z2400 15),Z3296⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1885 37),Z2646,Z3813⟩,⟨(R u85 Z1158 85),Z2043,Z2806,(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4049,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1230 u96 96),(R u57 Z2074 57),Z2852⟩,⟨⟨Z287,Z4152,Z287,Z287⟩,Z1536,Z2344,(R u57 Z3106 57)⟩,⟨(R (R u76 Z613 76) u108 108),Z1771,Z2471,Z3449⟩,⟨Z981,(R u101 Z1935 101),Z2681,Z3912⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4082,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2909⟩,⟨(R u1 Z408 1),Z1592,Z2367,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z719,Z1801,Z2554,Z3632⟩,⟨(R u85 Z1066 85),(R u37 Z1974 37),(R u37 (R u21 Z2720 21) 37),Z3960⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4110,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 (R u76 Z1430 76) 92),Z2211,(R u121 Z2936 121)⟩,⟨Z477,(R u101 (R u65 Z1692 65) 101),Z2385,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z792,Z1845,Z2593,Z3696⟩,⟨(R u85 Z1109 85),Z2020,Z2790,Z4010⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4132,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1496,(R u101 Z2311 101),(R u121 Z2980 121)⟩,⟨Z512,Z1749,Z2409,Z3304⟩,⟨Z901,(R u101 Z1891 101),Z2650,Z3823⟩,⟨(R u85 Z1168 85),Z2047,Z2814,(R Z4030 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4054 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1265 121),(R u121 Z2093 121),Z2862⟩,⟨⟨(R Z298 u69 69),Z4160,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1547 u96 96),Z2348,(R u57 Z3118 57)⟩,⟨Z651,Z1775,(R Z2484 u108 108),Z3496⟩,⟨Z1016,(R u101 Z1939 101),Z2686,Z3944⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4090,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1339,Z2161,(R u57 Z2924 57)⟩,⟨(R u65 Z437 65),(R (R Z1604 u79 79) u96 96),Z2371,Z3197⟩,⟨(R u15 Z730 15),Z1811,(R (R Z2563 u58 58) u178 178),Z3641⟩,⟨(R u21 Z1077 21),(R u101 Z1987 101),(R u101 (R u85 Z2746 85) 101),(R Z3985 u27 27)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4119,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 (R u76 Z1440 76) 92),(R Z2219 u108 108),(R u121 Z2940 121)⟩,⟨(R Z481 u12 12),Z1712,(R u15 Z2389 15),Z3258⟩,⟨(R u76 Z816 76),(R Z1865 u108 108),(R (R Z2616 u59 59) u179 179),Z3746⟩,⟨(R u21 Z1131 21),Z2025,Z2794,(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4137,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u32 Z1504 32),Z2325,(R u121 Z3027 121)⟩,⟨(R u76 Z542 76),Z1753,Z2416,(R Z3316 u96 96)⟩,⟨Z922,(R u101 Z1898 101),Z2658,Z3866⟩,⟨Z1182,Z2051,Z2829,(R Z4034 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4058 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1280 121),(R u121 Z2106 121),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z375 u136 136),Z4165,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1553,Z2354,(R u121 Z3138 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1787,Z2488,Z3517⟩,⟨Z1038,Z1958,Z2692,Z3950⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1376 92),(R Z2167 u108 108),(R u57 Z2928 57)⟩,⟨(R u65 Z447 65),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2375,Z3206⟩,⟨(R (R u15 Z748 15) u143 143),Z1818,Z2573,Z3651⟩,⟨(R u21 Z1083 21),(R u101 Z1999 101),Z2766,Z3994⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4124,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1456 21),Z2276,(R u121 Z2944 121)⟩,⟨Z495,Z1726,Z2394,Z3262⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1869 u108 108),Z2642,Z3773⟩,⟨(R u21 Z1142 21),Z2031,Z2798,(R Z4022 u20 20)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4141,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u32 Z1512 32),Z2333,(R u121 Z3038 121)⟩,⟨Z554,Z1757,(R Z2434 u79 79),Z3321⟩,⟨Z928,(R u37 Z1907 37),(R Z2670 u20 20),Z3899⟩,⟨(R u32 Z1197 32),Z2056,Z2838,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4046,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1220,Z2064,Z2849⟩,⟨⟨(R u76 Z187 76),Z4147,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1518,Z2341,(R u92 Z3096 92)⟩,⟨(R u92 (R u76 Z599 76) 92),Z1763,(R (R Z2459 u64 64) u176 176),Z3352⟩,⟨Z971,(R u101 Z1932 101),Z2678,Z3907⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4063 u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1305,Z2135,Z2906⟩,⟨Z403,(R u32 (R u15 Z1563 15) 32),Z2362,Z3166⟩,⟨Z709,Z1798,Z2541,Z3545⟩,⟨(R u85 Z1061 85),(R u37 Z1970 37),(R u37 (R u21 Z2710 21) 37),Z3957⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4106,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1422 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2933 121)⟩,⟨Z466,(R u37 (R u1 Z1672 1) 37),Z2381,Z3211⟩,⟨(R u15 Z786 15),(R (R Z1842 u44 44) u164 164),Z2590,Z3668⟩,⟨(R u85 Z1106 85),Z2017,Z2776,Z4004⟩⟩,⟨⟨⟨Z148,Z4129,Z148,Z148⟩,(R u85 Z1482 85),(R Z2299 u173 173),(R u121 Z2977 121)⟩,⟨Z503,Z1734,(R u15 Z2401 15),Z3298⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R Z1888 u5 5) 37),Z2647,Z3816⟩,⟨(R u85 Z1159 85),Z2044,Z2811,(R Z4027 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4051 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1235,(R u57 Z2076 57),Z2855⟩,⟨⟨Z288,Z4153,Z288,Z288⟩,Z1544,Z2345,(R u57 Z3111 57)⟩,⟨(R u15 Z621 15),Z1772,Z2475,Z3488⟩,⟨Z982,(R u101 Z1936 101),Z2683,Z3916⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2142 u58 58) u170 170),Z2910⟩,⟨(R u1 Z415 1),Z1597,Z2368,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z722,Z1808,Z2557,Z3635⟩,⟨(R u85 Z1069 85),(R Z1983 u167 167),(R u101 (R u85 Z2736 85) 101),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4112,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u92 (R u76 Z1434 76) 92),Z2214,(R u121 Z2937 121)⟩,⟨Z478,(R u101 (R u65 Z1698 65) 101),(R u15 Z2386 15),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u32 Z793 32),Z1850,Z2594,Z3697⟩,⟨(R u85 Z1111 85),Z2022,Z2791,Z4012⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4133,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1500,(R u101 Z2313 101),(R u121 Z2981 121)⟩,⟨(R u15 Z525 15),Z1750,Z2411,Z3307⟩,⟨Z903,(R u101 Z1894 101),Z2652,Z3824⟩,⟨(R u85 Z1169 85),Z2048,Z2815,(R Z4031 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4055 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1271 121),(R u121 Z2096 121),Z2863⟩,⟨⟨(R u15 Z309 15),Z4161,(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1548 u96 96),Z2349,Z3129⟩,⟨Z654,Z1782,Z2485,Z3500⟩,⟨(R u92 Z1020 92),(R u101 Z1940 101),Z2687,(R Z3945 u27 27)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4093,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1372 92),(R Z2164 u108 108),(R u57 Z2925 57)⟩,⟨(R u65 Z440 65),(R u32 Z1608 32),Z2372,Z3198⟩,⟨(R u15 Z731 15),Z1813,(R (R Z2565 u58 58) u178 178),Z3644⟩,⟨(R u21 Z1078 21),(R u101 Z1995 101),Z2753,(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4120,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R u92 Z1442 92) u96 96),(R Z2220 u108 108),(R u121 Z2941 121)⟩,⟨(R u76 Z486 76),Z1723,Z2390,Z3259⟩,⟨Z818,(R Z1866 u108 108),(R (R Z2618 u59 59) u179 179),Z3747⟩,⟨(R u21 Z1133 21),Z2028,Z2795,(R (R Z4018 u20 20) u27 27)⟩⟩,⟨⟨⟨Z179,Z4138,Z179,Z179⟩,Z1507,Z2329,(R u121 Z3028 121)⟩,⟨(R u76 Z546 76),Z1754,Z2420,Z3317⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),Z2659,Z3868⟩,⟨(R u32 Z1190 32),Z2052,Z2830,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4059 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1282,(R u121 Z2109 121),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z378 u136 136),Z4167,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u32 (R u15 Z1556 15) 32),Z2356,(R u121 Z3143 121)⟩,⟨Z671,Z1788,(R u57 Z2490 57),Z3519⟩,⟨(R u21 Z1044 21),(R u37 Z1959 37),Z2693,Z3951⟩⟩,⟨⟨⟨Z87,Z4101,Z87,Z87⟩,(R u92 Z1377 92),Z2168,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u65 Z449 65),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2377,Z3207⟩,⟨Z777,Z1819,Z2579,Z3661⟩,⟨(R u21 Z1085 21),(R u101 Z2000 101),Z2767,Z3996⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4125,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1470 u157 157),(R u37 Z2278 37),(R u121 Z2945 121)⟩,⟨(R u76 Z496 76),Z1727,(R u15 Z2395 15),Z3263⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1870 u108 108),Z2643,Z3774⟩,⟨(R u21 Z1144 21),Z2034,Z2802,(R Z4023 u20 20)⟩⟩,⟨⟨⟨Z183,Z4142,Z183,Z183⟩,(R u32 Z1513 32),Z2335,(R u121 Z3039 121)⟩,⟨Z558,Z1758,Z2435,Z3322⟩,⟨Z930,(R u37 Z1908 37),Z2674,(R Z3900 u20 20)⟩,⟨(R u32 Z1202 32),Z2057,Z2839,Z4041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
