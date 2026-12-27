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
private def s2506472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033761888) (lf 57349) (lf 57349)) (lf 15906218149) (lf 132506252353741) (lf 9372026984762365821102)) (node (node (lf 13490069641) (lf 131955623329876) (lf 13490069641) (lf 13490069641)) (lf 2039977) (lf 1126021967331868826) (lf 2039929)) (node (lf 117110136348821) (lf 97926681115943859833552900) (lf 6913040483) (lf 3252619)) (node (lf 319523) (lf 1695949) (lf 136905372803241) (lf 3342703))) (node (node (node (lf 873787397950718084) (lf 126455917625396) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745419407) (lf 102157552558725185994768402) (lf 141303419347153)) (node (node (lf 113261375774854) (lf 15772418144) (lf 113261375774854) (lf 113261375774854)) (lf 68723570860085) (lf 68725718491165) (lf 17114816699)) (node (lf 1220745) (lf 56630151028807) (lf 9003074085041039229092) (lf 3227941)) (node (lf 125906229436549) (lf 14027432133) (lf 1925347) (lf 9664552976))) (node (node (node (lf 7231862348606289805445) (lf 15302418532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318390276241) (lf 134154714497220) (lf 2023669)) (node (node (lf 5570207763) (lf 138553901154406) (lf 5570207763) (lf 5570207763)) (lf 139100905971885) (lf 8523604059) (lf 1139548161054703804)) (node (lf 51131384569877) (lf 127008023109831) (lf 9076870068535266394278) (lf 3326269)) (node (lf 11342766217) (lf 14966972615) (lf 132507057823917) (lf 126454307012636))) (node (node (node (lf 13356032135) (lf 117661166649416) (lf 13356032135) (lf 13356032135)) (lf 33538661720085) (lf 999917328870719638) (lf 16980582645)) (node (lf 46732801122309) (lf 581699) (lf 53332690051153) (lf 141304359002337)) (node (lf 51679194202126) (lf 128107132035271) (lf 132506789404901) (lf 3211601)) (node (lf 1532079) (lf 62128917192777) (lf 69826438291535) (lf 14362632278)))) (node (node (node (node (lf 548871) (lf 1925288) (lf 548871) (lf 548871)) (lf 1433647) (lf 123709085524113) (lf 62129856946225)) (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 8254890043) (lf 68725718605909) (lf 2056315)) (node (lf 5838659603) (lf 125908377215173) (lf 59930162520101) (lf 3350935)) (node (lf 1466531) (lf 1695939) (lf 9150666052579048063144) (lf 3277179))) (node (node (node (lf 4630585349) (lf 136351522422836) (lf 4630585349) (lf 4630585349)) (lf 16040452239) (lf 14698602707) (lf 9445818464107210014896)) (node (node (lf 44533509398537) (lf 139653010145376) (lf 44533509398537) (lf 44533509398537)) (lf 8389107765) (lf 1826911) (lf 68727731888189)) (node (lf 102814874558611) (lf 56629748359175) (lf 9003074085041038983332) (lf 3309863)) (node (lf 6912598055) (lf 15906480269) (lf 62129722662989) (lf 138548129792016))) (node (node (node (lf 4764803079) (lf 1925187) (lf 4764803079) (lf 4764803079)) (lf 1080961229026328720) (lf 1098995421161226388) (lf 2007219)) (node (node (lf 10403111059) (lf 16643981419) (lf 10403111059) (lf 10403111059)) (lf 1135011022429913260) (lf 8523604047) (lf 8523825262)) (node (lf 86322065875085) (lf 7896134315035445444742) (lf 9076870067985174806694) (lf 3293509)) (node (lf 15637749925) (lf 16040714383) (lf 139104127590605) (lf 136349911810076))) (node (node (node (lf 1188959098322862084) (lf 13422649416) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 32988905898004) (lf 9076798001593970114710) (lf 16980549861)) (node (lf 14295408787) (lf 1630403) (lf 53332622934048) (lf 141304224751857)) (node (lf 6509830173) (lf 1044949476249747652) (lf 136905372803303) (lf 3293533)) (node (lf 1053944579064430754) (lf 101553310987325458780586000) (lf 110621361578709332567638062) (lf 1335403)))) (node (node (node (node (lf 1204357) (lf 17047027838) (lf 1204357) (lf 1204357)) (lf 3154436111) (lf 8855378520966094717072) (lf 508967238281003088)) (node (node (lf 1171471) (lf 15772336214) (lf 1171471) (lf 1171471)) (lf 16845873339) (lf 68725987057749) (lf 8523833435)) (node (lf 5838659591) (lf 117111747289221) (lf 486445941139456036) (lf 3211535)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 9150666052578913616040) (lf 98965710602256))) (node (node (node (lf 10000343173) (lf 13423370312) (lf 10000343173) (lf 10000343173)) (lf 7583703087) (lf 51132995625029) (lf 9445818463007429755056)) (node (node (lf 7674566190327676371080) (lf 131956697071716) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 68723570810925) (lf 53332690001999) (lf 68727664771132)) (node (lf 102265051635858) (lf 98531217785703672605851654) (lf 61029808136231) (lf 3260715)) (node (lf 127005338443943) (lf 6376005711) (lf 68726792429645) (lf 98966515908636))) (node (node (node (lf 10134560903) (lf 16107724912) (lf 10134560903) (lf 10134560903)) (lf 3557187603) (lf 51682885648454) (lf 2023603)) (node (node (lf 14161240211) (lf 17046683755) (lf 14161240211) (lf 14161240211)) (lf 4094042145) (lf 123710025162959) (lf 9445881521099734106334)) (node (lf 846764701413228692) (lf 44535120453701) (lf 57731273498697) (lf 3342663)) (node (lf 385069) (lf 62127843434569) (lf 9298240007368015970476) (lf 1376419))) (node (node (node (lf 110512261111943) (lf 138551887888456) (lf 110512261111943) (lf 110512261111943)) (lf 9002857884217955877012) (lf 8255152219) (lf 16443547829)) (node (lf 10537312389) (lf 46734412161093) (lf 141302345490593) (lf 1157564759124410608)) (node (lf 2214830097) (lf 1044949476249731208) (lf 136904835915945) (lf 3228003)) (node (lf 7315267629) (lf 132505178595529) (lf 140203907735759) (lf 16912769148)))) (node (node (node (node (lf 1335431) (lf 116560312827956) (lf 1335431) (lf 1335431)) (lf 12819243183) (lf 6107603027) (lf 141303419363565)) (node (node (lf 113809185431687) (lf 139652339056726) (lf 113809185431687) (lf 113809185431687)) (lf 1548349) (lf 68725987057693) (lf 17114833147)) (node (lf 1237141) (lf 8412634141899923931268) (lf 130307766132933) (lf 3326229)) (node (lf 125905692598437) (lf 7315529805) (lf 876643) (lf 117657408552976))) (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (lf 11216124826914795126800) (lf 50583239802900) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 15435915366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103916399665309) (lf 6510338127) (lf 1153060609606975724)) (node (lf 119859250946194) (lf 113812943986823) (lf 495453140528185382) (lf 3211569)) (node (lf 1035923583015338118) (lf 7449862223) (lf 110016824881924623630434348) (lf 116558702215196))) (node (node (node (lf 11208351879) (lf 16913031292) (lf 11208351879) (lf 11208351879)) (lf 12550824083) (lf 423386199232135190) (lf 1859795)) (node (node (lf 46731190509587) (lf 139654083887216) (lf 46731190509587) (lf 46731190509587)) (lf 393248) (lf 140202699579599) (lf 9445881518900173848766)) (node (lf 2214813719) (lf 468418346611163144) (lf 66528037642341) (lf 3260747)) (node (lf 1417379) (lf 53331750395977) (lf 62129856897103) (lf 1335363))) (node (node (node (lf 11342520453) (lf 125358553464916) (lf 11342520453) (lf 11342520453)) (lf 311318) (lf 16846151899) (lf 16712130775)) (node (lf 14295408773) (lf 55530236715013) (lf 1153045214564843680) (lf 3162371)) (node (lf 15100813469) (lf 647235) (lf 132506789388457) (lf 3342701)) (node (lf 12685025453) (lf 132505178595473) (lf 140203773452463) (lf 1597608))))) (node (node (node (node (node (lf 155653) (lf 15302197348) (lf 155653) (lf 155653)) (lf 12684992653) (lf 123709085556881) (lf 9372022478413690945710)) (node (node (lf 110512261177481) (lf 136353669906516) (lf 110512261177481) (lf 110512261177481)) (lf 16644473000) (lf 53332555817045) (lf 17249018101)) (node (lf 117110136283269) (lf 117111747322053) (lf 106993846205060452603936802) (lf 3260675)) (node (lf 811043) (lf 1679555) (lf 132506789159081) (lf 3252619))) (node (node (node (lf 1089541) (lf 12080472116) (lf 1089541) (lf 1089541)) (lf 16040452263) (lf 14430150867) (lf 141303419314385)) (node (node (lf 1187857) (lf 131956428636256) (lf 1187857) (lf 1187857)) (lf 68723570860061) (lf 105180088500219139439820828) (lf 16846119099)) (node (lf 87970997764232) (lf 43435608825863) (lf 8707908163813707907236) (lf 3309861)) (node (lf 6641602578041397330052) (lf 15906513101) (lf 2056427) (lf 15771762704))) (node (node (node (lf 1105927) (lf 15435874371) (lf 1105927) (lf 1105927)) (lf 132503030833321) (lf 117112082825364) (lf 2056437)) (node (node (lf 10134659219) (lf 139653412798566) (lf 10134659219) (lf 10134659219)) (lf 139100905971869) (lf 69825364418639) (lf 1153060609204256956)) (node (lf 88521223397525) (lf 118211393151111) (lf 8781695141208057757862) (lf 3350935)) (node (lf 15637749927) (lf 16040714439) (lf 139104396091597) (lf 10469859356))) (node (node (node (lf 7305658333200028598407) (lf 123158724870216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 32988906012708) (lf 1108007568553951382) (lf 16712114405)) (node (lf 10182836931262867980292) (lf 680003) (lf 53332690051105) (lf 141304358969585)) (node (lf 51679194169358) (lf 114912455614601) (lf 136904835916005) (lf 3277139)) (node (lf 1925295) (lf 53331750363153) (lf 69826438291503) (lf 15033720928)))) (node (node (node (node (lf 548883) (lf 16107503728) (lf 548883) (lf 548883)) (lf 3288719399) (lf 132505178546321) (lf 62129856716849)) (node (node (lf 112710479093893) (lf 125358687682646) (lf 112710479093893) (lf 112710479093893)) (lf 549472143847866394) (lf 51133398294557) (lf 8523849851)) (node (lf 188423) (lf 117111478853765) (lf 59930430971973) (lf 3178761)) (node (lf 1859747) (lf 1794255) (lf 8855486620552901755048) (lf 85771570872336))) (node (node (node (lf 2483200005) (lf 138550545711156) (lf 2483200005) (lf 2483200005)) (lf 8781505959783715618958) (lf 14430134419) (lf 8892402629997261095088)) (node (node (lf 114910844559501) (lf 126459138850916) (lf 114910844559501) (lf 114910844559501)) (lf 4094009373) (lf 53332690034775) (lf 68726792364093)) (node (lf 120407060603027) (lf 56630151012359) (lf 1892455) (lf 3162411)) (node (lf 56628003266567) (lf 1062963875027648652) (lf 62129722662957) (lf 139647641436176))) (node (node (node (lf 2617434119) (lf 1597547) (lf 2617434119) (lf 2617434119)) (lf 1466419) (lf 134154714382484) (lf 2056439)) (node (node (lf 12013723795) (lf 16644923512) (lf 12013723795) (lf 12013723795)) (lf 12819316910) (lf 105785658228184424664186958) (lf 8523825246)) (node (lf 103914386186381) (lf 8486430125394151096454) (lf 1908841) (lf 3211591)) (node (lf 11879653513) (lf 8781650092566125265038) (lf 139104127590573) (lf 138548935098396))) (node (node (node (lf 9731907719) (lf 15772221512) (lf 9731907719) (lf 9731907719)) (lf 12685058227) (lf 1794139) (lf 16980549845)) (node (lf 99516339626131) (lf 1728707) (lf 53332622835744) (lf 141304224751841)) (node (lf 270353) (lf 936859236700815496) (lf 132506789404873) (lf 3342685)) (node (lf 1417261) (lf 101553901283135817486237712) (lf 140203907735783) (lf 1925283)))) (node (node (node (node (lf 1335429) (lf 12080144436) (lf 1335429) (lf 1335429)) (lf 7449468967) (lf 8855446076609906966672) (lf 508967238281003056)) (node (node (lf 1140973575) (lf 131955757547606) (lf 1140973575) (lf 1140973575)) (lf 12819325083) (lf 53332555767837) (lf 8523833403)) (node (lf 14429642899) (lf 125907840311429) (lf 468429893160960036) (lf 3178773)) (node (lf 10773132750418740527108) (lf 1679437) (lf 1925227) (lf 9664225296))) (node (node (node (lf 11074084997) (lf 14227767363) (lf 11074084997) (lf 11074084997)) (lf 3288702993) (lf 51132995624981) (lf 1007715)) (node (node (lf 7674638247921714299016) (lf 136354743648356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723570810909) (lf 69825498701911) (lf 68726725247036)) (node (lf 119857237680274) (lf 98531217821735768159698950) (lf 495453140528414790) (lf 3309867)) (node (lf 127004935774343) (lf 7449747535) (lf 68726792429613) (lf 10469531676))) (node (node (node (lf 11208302727) (lf 16643981379) (lf 11208302727) (lf 11208302727)) (lf 483379) (lf 51682885648406) (lf 2056419)) (node (node (lf 7748434236364146507923) (lf 17047576702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 491568) (lf 140202833862871) (lf 9445881521099734106302)) (node (lf 846764701413228684) (lf 57729796874311) (lf 66528037642343) (lf 3162443)) (node (lf 483373) (lf 44535523123217) (lf 9298226494919463764140) (lf 12080021539))) (node (node (node (lf 9731907717) (lf 139651399532616) (lf 9731907717) (lf 9731907717)) (lf 409638) (lf 6376087635) (lf 16443416757)) (node (lf 12147990677) (lf 55530505183301) (lf 140752589668560) (lf 1157564759124410592)) (node (lf 6509830173) (lf 647245) (lf 128108608430249) (lf 3178861)) (node (lf 4094009381) (lf 114912858284177) (lf 140203907735727) (lf 17046986878)))) (node (node (node (node (lf 1597575) (lf 117659824472116) (lf 1597575) (lf 1597575)) (lf 11879702671) (lf 5704933395) (lf 132507192107217)) (node (node (lf 95667176464518) (lf 125359358771296) (lf 95667176464518) (lf 95667176464518)) (lf 4094124085) (lf 68725718556749) (lf 16980599003)) (node (lf 1319063) (lf 8412670172895966150788) (lf 130307766132901) (lf 3293467)) (node (lf 125906229469349) (lf 6241755205) (lf 1007723) (lf 123154966773776))) (node (node (node (lf 11074183301) (lf 15033172035) (lf 11074183301) (lf 11074183301)) (lf 97318524493969) (lf 46734747664404) (lf 811059)) (node (node (lf 1204243) (lf 15772467302) (lf 1204243) (lf 1204243)) (lf 139100906021045) (lf 8523620447) (lf 9445872513900345131196)) (node (lf 1286173) (lf 127008023060679) (lf 135805726957799) (lf 3244337)) (node (lf 97318121824421) (lf 14027448519) (lf 110016824868412175078228012) (lf 117658213859356))) (node (node (node (lf 13355835527) (lf 17046683715) (lf 13355835527) (lf 13355835527)) (lf 837768498751226002) (lf 122609976631495) (lf 1859763)) (node (node (lf 46732801122323) (lf 138555109113976) (lf 46732801122323) (lf 46732801122323)) (lf 4026925088) (lf 1144037465621479630) (lf 9408965512754617893054)) (node (lf 6375612443) (lf 468418346611146760) (lf 62129454227529) (lf 3293515)) (node (lf 1532077) (lf 62127843418185) (lf 62129856897071) (lf 1597603))) (node (node (node (lf 13490004101) (lf 126458065109076) (lf 13490004101) (lf 13490004101)) (lf 1482921) (lf 14967070875) (lf 17114783975)) (node (lf 14295670933) (lf 55531042086981) (lf 1153045214564843680) (lf 3187075)) (node (lf 123705863938193) (lf 745551) (lf 136904835899593) (lf 3211631)) (node (lf 15906250925) (lf 123709085556937) (lf 131407143362735) (lf 13423149128))))) (node (node (node (node (node (lf 548869) (lf 15436415078) (lf 548869) (lf 548869)) (lf 15906349229) (lf 132505178579089) (lf 1974385)) (node (node (lf 13490266249) (lf 138552693194836) (lf 13490266249) (lf 13490266249)) (lf 1531963) (lf 68725987057755) (lf 17249018089)) (node (lf 1237015) (lf 125907840344261) (lf 15504023779) (lf 3293443)) (node (lf 1351843) (lf 1794253) (lf 136904835670185) (lf 3187075))) (node (node (node (lf 1409359877) (lf 15772057652) (lf 1409359877) (lf 1409359877)) (lf 12819226767) (lf 14698586323) (lf 141303419117745)) (node (node (lf 44533509398543) (lf 136354475212896) (lf 44533509398543) (lf 44533509398543)) (lf 4094074925) (lf 105181121531399715726917660) (lf 2072701)) (node (lf 1269787) (lf 56630687899719) (lf 9003056068993060733092) (lf 3326245)) (node (lf 1368103) (lf 15906480325) (lf 1941613) (lf 131951059927056))) (node (node (node (lf 1543577607) (lf 15436636262) (lf 1543577607) (lf 1543577607)) (lf 132503030833297) (lf 134154714497172) (lf 2007267)) (node (node (lf 10403094675) (lf 16107044971) (lf 10403094675) (lf 10403094675)) (lf 139100905906333) (lf 6376054863) (lf 2089087)) (node (lf 88521223397517) (lf 127007486173319) (lf 9076843046387410583718) (lf 3178821)) (node (lf 11879653541) (lf 13893165199) (lf 139104396091565) (lf 15771861020))) (node (node (node (lf 1122313) (lf 125357748158536) (lf 1122313) (lf 1122313)) (lf 32988906012692) (lf 1108003719927611542) (lf 16712114389)) (node (lf 10182981046450943836164) (lf 811075) (lf 53332622934096) (lf 141304358969569)) (node (lf 1318945) (lf 128107132035269) (lf 128108608659657) (lf 3178845)) (node (lf 1532067) (lf 62127843385361) (lf 69826438094895) (lf 15302156388)))) (node (node (node (node (lf 9518817198302440767492) (lf 16644374648) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719375) (lf 132506252353681) (lf 62129722695729)) (node (node (lf 112711552966797) (lf 126458199326806) (lf 112711552966797) (lf 112711552966797)) (lf 12819341499) (lf 68725718605853) (lf 8389615707)) (node (lf 5838659591) (lf 125907571875973) (lf 59930162274341) (lf 3211529)) (node (lf 1351717) (lf 1925327) (lf 9150634525732254580904) (lf 10939924496))) (node (node (node (lf 4630683653) (lf 139650057355316) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 14698569875) (lf 9445818464107209818288)) (node (node (lf 114910844690577) (lf 15301697636) (lf 114910844690577) (lf 114910844690577)) (lf 8389107757) (lf 69825498701915) (lf 68727664902236)) (node (lf 120409073885339) (lf 56630687883271) (lf 61029942616135) (lf 3195179)) (node (lf 6912532487) (lf 1695823) (lf 68727060930637) (lf 10940022812))) (node (node (node (lf 4764917767) (lf 1925315) (lf 4764917767) (lf 4764917767)) (lf 434227) (lf 1761367) (lf 2023651)) (node (node (lf 14161207443) (lf 16912449643) (lf 14161207443) (lf 14161207443)) (lf 17047216314) (lf 123710025195735) (lf 8523726942)) (node (lf 103914654638229) (lf 8486466157489704943750) (lf 62129454243941) (lf 3227975)) (node (lf 15637815465) (lf 1712209) (lf 130307497500845) (lf 139648446742556))) (node (node (node (lf 11342520455) (lf 131954818023496) (lf 11342520455) (lf 11342520455)) (lf 12685058213) (lf 6376104027) (lf 16980549813)) (node (lf 117108525670547) (lf 1859779) (lf 53332488618016) (lf 141304224686305)) (node (lf 6509830161) (lf 1044945627757707400) (lf 132506789404841) (lf 3211615)) (node (lf 3288703013) (lf 101553901350691461298487312) (lf 132507192058063) (lf 16107462768)))) (node (node (node (node (lf 1597573) (lf 13087703092) (lf 1597573) (lf 1597573)) (lf 495422350444249102) (lf 1728595) (lf 508967238012370992)) (node (node (lf 9961593105863934074886) (lf 136353804124246) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12550824091) (lf 68725987057741) (lf 8255135803)) (node (lf 14429642887) (lf 125908377182341) (lf 486444291670442020) (lf 3227925)) (node (lf 10773348923200854310916) (lf 5436448837) (lf 893035) (lf 13087408144))) (node (node (node (lf 13221568645) (lf 14228676692) (lf 13221568645) (lf 13221568645)) (lf 7583703085) (lf 51132995510293) (lf 1007699)) (node (node (lf 7674638256168252850316) (lf 138553766936676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723570745373) (lf 6510338135) (lf 141304224719037)) (node (lf 119859250954395) (lf 118211393167559) (lf 495453140528414758) (lf 3326251)) (node (lf 127005338427527) (lf 6375989319) (lf 110016824881924623630630988) (lf 13087506460))) (node (node (node (lf 13355786375) (lf 16644595832) (lf 13355786375) (lf 13355786375)) (lf 417811) (lf 47834259308566) (lf 2056403)) (node (node (lf 1220629) (lf 136355548954736) (lf 1220629) (lf 1220629)) (lf 491552) (lf 140202833862863) (lf 9445881521099733975230)) (node (lf 846763051944411276) (lf 468418346611163204) (lf 62129454243913) (lf 3195211)) (node (lf 10994736881380318609442) (lf 62128917192783) (lf 1957999) (lf 12080930868))) (node (node (node (lf 92918464454789) (lf 117661971955796) (lf 92918464454789) (lf 92918464454789)) (lf 409622) (lf 8255168603) (lf 17114800375)) (node (lf 14295474325) (lf 55531042054213) (lf 123709957996704) (lf 1157564758855909600)) (node (lf 6509830161) (lf 630851) (lf 136905372803301) (lf 3244397)) (node (lf 7315234853) (lf 132506252353743) (lf 132507191861423) (lf 12080971828)))) (node (node (node (node (lf 1335443) (lf 123157382692916) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 6107619411) (lf 141303419363537)) (node (node (lf 113259362508934) (lf 126458870415456) (lf 113259362508934) (lf 113259362508934)) (lf 4094124061) (lf 51132995575837) (lf 16980598971)) (node (lf 1237129) (lf 1630279) (lf 130307497435301) (lf 3178789)) (node (lf 125905424130181) (lf 7315497029) (lf 1941739) (lf 125353990062096))) (node (node (node (lf 13221666949) (lf 15033983072) (lf 13221666949) (lf 13221666949)) (lf 132503030849705) (lf 414377900465750036) (lf 679987)) (node (node (lf 1543675923) (lf 131956831289446) (lf 1543675923) (lf 1543675923)) (lf 139100906021021) (lf 69825364451415) (lf 1153060609606975676)) (node (lf 51129505521691) (lf 118210990497927) (lf 131407277777095) (lf 3309873)) (node (lf 11342766245) (lf 14966989007) (lf 139104396091621) (lf 123155772080156))) (node (node (node (lf 11208417415) (lf 17047249022) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 122609976533143) (lf 1728691)) (node (node (lf 46731190509573) (lf 139654620758136) (lf 46731190509573) (lf 46731190509573)) (lf 1597507) (lf 1144036915530088654) (lf 141304359002361)) (node (lf 6375612439) (lf 114912455614661) (lf 66527500738633) (lf 3342667)) (node (lf 1925293) (lf 62128917192781) (lf 69826572574799) (lf 13423108168))) (node (node (node (lf 110512261111941) (lf 14227955796) (lf 110512261111941) (lf 110512261111941)) (lf 16711590057) (lf 14698569883) (lf 17114783959)) (node (lf 99516339626117) (lf 55531042021381) (lf 140752589553824) (lf 3195139)) (node (lf 15100813457) (lf 745539) (lf 128108474212521) (lf 3285391)) (node (lf 12684992677) (lf 132505178579145) (lf 140203773255855) (lf 14228455508))))) (node (node (node (node (node (lf 155655) (lf 1376363) (lf 155655) (lf 155655)) (lf 15906218125) (lf 132506252353737) (lf 62129856946257)) (node (node (lf 86321394720901) (lf 139652204838996) (lf 86321394720901) (lf 86321394720901)) (lf 4094124083) (lf 53332555816989) (lf 1153058410315284712)) (node (lf 188435) (lf 112713432342661) (lf 1876069) (lf 3326211)) (node (lf 1368227) (lf 1925325) (lf 9150666052579048063176) (lf 3219847))) (node (node (node (lf 2483101701) (lf 131953475846196) (lf 2483101701) (lf 2483101701)) (lf 16040583343) (lf 14295916691) (lf 9445818464107210014928)) (node (node (lf 44532435656713) (lf 138553498501216) (lf 44532435656713) (lf 44532435656713)) (lf 4094074909) (lf 105181121517887267174711324) (lf 68727732019293)) (node (lf 10404369013426366930962) (lf 47833655336967) (lf 9003074083391570215076) (lf 3211559)) (node (lf 3154436103) (lf 13758931085) (lf 68727060930661) (lf 136349106503696))) (node (node (node (lf 2617319431) (lf 876611) (lf 2617319431) (lf 2617319431)) (lf 132503030800529) (lf 1098995421161226388) (lf 2007251)) (node (node (lf 12013707411) (lf 16108052592) (lf 12013707411) (lf 12013707411)) (lf 851282596235411612) (lf 8523604055) (lf 69827176546398)) (node (lf 103914654638235) (lf 127008023044231) (lf 9076870068535266164902) (lf 3227973)) (node (lf 11342749833) (lf 16040845519) (lf 132507057627309) (lf 131951865233436))) (node (node (node (lf 40133315338247) (lf 126457259802696) (lf 40133315338247) (lf 40133315338247)) (lf 29140413874196) (lf 1108007568553853078) (lf 16712114357)) (node (lf 10537312403) (lf 1614019) (lf 436900847076114464) (lf 141304358904033)) (node (lf 270365) (lf 114912455598217) (lf 128108608659625) (lf 3277149)) (node (lf 1925307) (lf 62128917192721) (lf 110620845065368920025317422) (lf 15436374118)))) (node (node (node (node (lf 1106053) (lf 16912810108) (lf 1106053) (lf 1106053)) (lf 7449485359) (lf 8855446076609906966728) (lf 62129722499121)) (node (node (lf 918828891648401540) (lf 14362173526) (lf 918828891648401540) (lf 918828891648401540)) (lf 12685107355) (lf 53332555767885) (lf 8389615675)) (node (lf 712727) (lf 125908377247941) (lf 486445941139456068) (lf 3326217)) (node (lf 55528894341157) (lf 1794243) (lf 9150666052579047833768) (lf 11275468816))) (node (node (node (lf 4630814725) (lf 13422362691) (lf 4630814725) (lf 4630814725)) (lf 3288719377) (lf 1744981) (lf 9445818464106941382832)) (node (node (lf 6493974569610265067656) (lf 15772450916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8389107741) (lf 6510338139) (lf 68727664902204)) (node (lf 120409073868947) (lf 98530627489893313900199942) (lf 61029942616103) (lf 3244331)) (node (lf 10847144907794593103878) (lf 5436465223) (lf 68727060930605) (lf 11275567132))) (node (node (node (lf 4765048839) (lf 16107044931) (lf 4765048839) (lf 4765048839)) (lf 3959857203) (lf 52232641372183) (lf 2023635)) (node (node (lf 12013756563) (lf 16913358972) (lf 12013756563) (lf 12013756563)) (lf 17047216302) (lf 140202833862875) (lf 69827176546398)) (node (lf 720662262378037388) (lf 1646665) (lf 66527500755045) (lf 3293511)) (node (lf 8560081976655523119240) (lf 53331750412361) (lf 8855504637150434525356) (lf 1376291))) (node (node (node (lf 13490004103) (lf 136352864600136) (lf 13490004103) (lf 13490004103)) (lf 103915996881045) (lf 6241869907) (lf 16443547861)) (node (lf 117110136283283) (lf 1613893) (lf 123710025113761) (lf 141303956250849)) (node (lf 794657) (lf 1044949476249747592) (lf 136904835915977) (lf 3318163)) (node (lf 4094042157) (lf 123709085573321) (lf 132507192058031) (lf 16644333688)))) (node (node (node (node (lf 1204359) (lf 109963242962996) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 5839167571) (lf 508966138500743216)) (node (node (lf 96216999387271) (lf 138552827412566) (lf 96216999387271) (lf 96216999387271)) (lf 16845856923) (lf 53332555702301) (lf 114248139091603012690067514)) (node (lf 10134659209) (lf 7822338331541218279556) (lf 486445941139210276) (lf 3293461)) (node (lf 99517413531813) (lf 6241787981) (lf 909419) (lf 116557896908816))) (node (node (node (lf 11074117765) (lf 14362001475) (lf 11074117765) (lf 11074117765)) (lf 7583703057) (lf 50583239802948) (lf 1007667)) (node (node (lf 7674638256168252850312) (lf 139653278580836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 95509714816837451367415836) (lf 69825498701903) (lf 141304224653501)) (node (lf 981886983818403986) (lf 127007486189767) (lf 468430992672604198) (lf 3178801)) (node (lf 783718705347707014) (lf 7449731143) (lf 110016382146554406048989228) (lf 109961632350236))) (node (node (node (lf 10134610055) (lf 16912449603) (lf 10134610055) (lf 10134610055)) (lf 12550840499) (lf 51682885550102) (lf 2056371)) (node (node (lf 29139004465171) (lf 138554572243056) (lf 29139004465171) (lf 29139004465171)) (lf 4026925088) (lf 140202699612375) (lf 9445881521099197104318)) (node (lf 846764701413179532) (lf 468414498119122952) (lf 66527500755017) (lf 3244363)) (node (lf 1433773) (lf 53331750412305) (lf 69826572574823) (lf 548899))) (node (node (node (lf 110510650499205) (lf 123159530176596) (lf 110510650499205) (lf 110510650499205)) (lf 3355754518) (lf 6376087579) (lf 16712130791)) (node (lf 12147925125) (lf 46734143692805) (lf 140752589668512) (lf 1157563659344281824)) (node (lf 10805813393) (lf 745549) (lf 132506789388489) (lf 3309933)) (node (lf 7315365933) (lf 123709085573265) (lf 140203773452495) (lf 1376323)))) (node (node (node (node (lf 1597587) (lf 125356405981236) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 5839151123) (lf 132507057856721)) (node (node (lf 113261375783055) (lf 15033262176) (lf 113261375783055) (lf 113261375783055)) (lf 8389107771) (lf 68725718556701) (lf 17114816731)) (node (lf 1319061) (lf 47834058006599) (lf 9003074085041039229124) (lf 3195173)) (node (lf 125906229502117) (lf 7315628109) (lf 1958123) (lf 126453501706256))) (node (node (node (lf 13221798021) (lf 15301640259) (lf 13221798021) (lf 13221798021)) (lf 132503030849681) (lf 50583239688212) (lf 67076786634802)) (node (node (lf 3422724115) (lf 136354877866086) (lf 3422724115) (lf 3422724115)) (lf 103915996946589) (lf 6376087639) (lf 1153060609606910140)) (node (lf 51129505521685) (lf 127007083520135) (lf 9076870068535266394310) (lf 3277117)) (node (lf 11879653543) (lf 16040730831) (lf 132507057823949) (lf 125354795368476))) (node (node (node (lf 13355901063) (lf 116561655005256) (lf 13355901063) (lf 13355901063)) (lf 29140480991253) (lf 1108007568553951430) (lf 9224480056518695862450)) (node (node (lf 46732801187861) (lf 139654889193596) (lf 46732801187861) (lf 46732801187861)) (lf 565315) (lf 1843297) (lf 141304359002353)) (node (lf 17593931055118) (lf 110514274869385) (lf 66528037642313) (lf 3178833)) (node (lf 1433763) (lf 53331750395921) (lf 69826572574767) (lf 14228414548))) (node (node (node (lf 11342585993) (lf 15772319828) (lf 11342585993) (lf 11342585993)) (lf 2039989) (lf 16846119067) (lf 16577781975)) (node (lf 117108525670533) (lf 97926681079912863791333380) (lf 1859683) (lf 3227907)) (node (lf 303139) (lf 12175328519692063703106) (lf 136905372803273) (lf 3309935)) (node (lf 11611185293) (lf 114912724066449) (lf 8855513644349823500462) (lf 14362673238))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb5234bc59b0d2d 0xc9422848e182ce 0x239634586ca91c7 0x10da473c41708a5) (w 0x1b2a474c6ad0c6a 0xe9c04748eb8c6a 0x1b0c32186be91db 0x19f426c845e8d7f)) (q (w 0x14dc31d82768d87 0x23c625d88e491df 0x14a2479c3a702a9 0x652291c5230c8a) (w 0x3437c86fb0e3a 0x23d62eb86c88a53 0x23de32786550da1 0x11142de803d0631))) (q (q (w 0x19ac34d86b90882 0x31409848f9884a 0xa3c09c41438286 0x9d247dc14f02ae) (w 0x23fe36588fd8c6e 0x110a480c63d08a5 0x1112221c44b0c8e 0x112e33586b90caa)) (q (w 0x43c481c24d04e9 0x241e34c86b8920b 0x105c21c49098cd6 0x243633e84629217) (w 0x1152487c68b0d61 0x244e20b8911821e 0x105c08784c708a5 0x11843278466922b)))) (q (q (q (w 0x119e268833508c3 0x245e081830b088d 0x241e33086dd120d 0x209c41585bd103d) (w 0x246e32586b89233 0x111248ec5010a65 0x1e1c3aa491f81f6 0x248e34c86bc9243)) (q (w 0x1a1a492c41708a1 0x199434349278cc2 0x24ae13f880c9253 0x1b74343492d84f6) (w 0x24c62a98614925f 0x1142499c33d00c5 0x18e428949358c72 0x24e62de851e926f))) (q (q (w 0x151249dc57d0a3d 0xcec232493d8676 0x250634586c6927f 0x10ea4a1c3030881) (w 0x1a2c3644945882e 0x1fd41408828928f 0x19cc48f4949925a 0x66c45781e8923f)) (q (w 0x11820cbc185032e 0x2536269894b867a 0x226a4a7c6e11245 0xa043d749518a9e) (w 0x3ec3dc49538f92 0x93413349558f62 0x846108827292af 0x13f24acc3030885))))) (q (q (q (q (w 0x16f435f495b880e 0x1984335888292bb 0x19b4335881892bf 0x1ccc3b7875a92c3) (w 0x7a24b1c1d506fe 0x105423249658be6 0x25a619e802092cf 0x1cd60ea87090e69)) (q (w 0x11124b5c64708c9 0x18ec289496d8846 0xb0c33686bc92df 0x3cc07a881892e3) (w 0x175c366495592aa 0x25d6335844492e7 0x25de1b683a106dd 0x21563f788550041))) (q (q (w 0x1afa4bcc6470d79 0xcf4232497b8b86 0x25a6174896892fb 0x252a4bfc4f10d79) (w 0x5e40914981899a 0x261614088109307 0x12024c3c6910d95 0x18f421d49898d36)) (q (w 0x1cce39981d49317 0x22924c6c66b129d 0x12024c7c8010502 0x1b324c8c42d0256) (w 0x23ac22949938baa 0xd0419b8860932b 0x26661538264932f 0x934132499b849a)))) (q (q (q (w 0x48a4cfc2b3133b 0xc5422349a18102 0x269625486ca9347 0xb6a4d3c2a9121d) (w 0x1e1439549a9846e 0x26ae07281d50e26 0x197a4d6c3090a49 0xf8427546a38d46)) (q (w 0xdfc490877a935f 0x4e40a849218bce 0x26ce17783549363 0x9ca4dac16f05b1) (w 0x1a6436849b7849a 0x26ee3c186fe9373 0x17424dec00d0e5e 0x26fe28f85250402))) (q (q (w 0xaee15d82c103d1 0xdfc00689bb0ead 0x270612682629377 0x14424e1c7830ead) (w 0x12cc22849c58c66 0x272617a8436938f 0x10da4e5c17509d9 0x172428f49cd85de)) (q (w 0x274614c82d6939f 0x197a4e9c5c90a41 0x9ca4eac2590d3a 0xb140f449d78c76) (w 0x88405042c5857a 0x276e25d86ca93b3 0x1482383c7090e0d 0x18e428741bd837a)))))) (q (q (q (q (q (w 0x147a4eec4370e13 0x1a2c35649df85de 0x278e34d865e93c3 0x279624980df0871) (w 0x9924f3c2f5087d 0x27ae12689e98552 0xe424f6c3e109d9 0x18bc31483bb0b8e)) (q (w 0x7ec31345c785d2 0xaa416a41fb8c5e 0x189c0fd85d293df 0x85c0df81b68ba7) (w 0x27ce35081e893e3 0xb6a4fac5af0d5d 0x27e631789f7845a 0x324fdc6090d5d))) (q (q (w 0x147a37fc7010dfe 0x18f421c47018cc6 0x169c35649fd84ce 0x205c17a881e93ff) (w 0x280e39a87809403 0x7a2502c39d0d59 0x26f40ea4a078362 0x28261f184ec937b)) (q (w 0xd52505c63704c9 0x1cbc0ea4a0d87c2 0x283e319850e8e5f 0x7a23abc75706fd) (w 0x1ac215cc2bf0572 0x284621b82bf8c6a 0x284e17a855b06a9 0x275250ac1db0595)))) (q (q (q (w 0x124c21f49d58856 0x28664c58266942f 0x96a4f6c49313d9 0x21c0ab4a1b819e) (w 0x287e2e58520943b 0x10da510c6370d95 0x1be40064a23891e 0x124c27446f98df6)) (q (w 0x27ce2d189f28df7 0x289616c860b09d9 0x27c2513c6990da5 0x105c22a49f1830e) (w 0x28ae18a85249453 0x1ac2516c4a909d5 0x110a517c2650c6e 0x2242074a31862a))) (q (q (w 0x28ce0bb80af016e 0x2c251ac6811291 0x1fc05b4a3780e6 0x28ee06f82649473) (w 0x108c2314a3d8566 0x16bc15886ae947f 0x28de0438a369483 0x26da521c28f0591)) (q (w 0x291e51a8a45834a 0x1aba51cc2471471 0x292e2d38a498552 0x293629283a50a41) (w 0x1482527c3bb09e9 0x1a044c74a518b4a 0x294e0b282d4931f 0x1ac252ac4c70d95))))) (q (q (q (q (w 0x127c4854a57893e 0x18bc1d1862894b3 0x14cc31986ce94b7 0x297624f84388d9f) (w 0xdac1b684070b11 0x2986268845e94bf 0x298e21484cd08bd 0x295a532c5010a69)) (q (w 0xf0c3004a578d16 0x17842f1896294cf 0x29ae31c853694d3 0x14ca536c4c711c9) (w 0xfec27e4a6f8c66 0xfd426884fa94e3 0x29d620084fc94e7 0x1aba53bc4cd09ed))) (q (q (w 0xc742a44a798b4e 0x29ac22a4a7b8baa 0x87c02e81b694d7 0x29fe2de86ba94fb) (w 0x21ea540c6bb119d 0x1512541c8810bae 0x3ec2234a8580aa 0x2a2633d8544950f)) (q (w 0x1522545c3e506b5 0x108c5434a8d8cfe 0xe8c27e4a8f8ce6 0x1c1e383800c9523) (w 0x1182549c67b0a81 0x134c2304a95899a 0x158433f8544952f 0xcfc1b74a998a0a)))) (q (q (q (w 0x2a76269890c9537 0x295a54fc5d70c25 0xf9430b4aa1855e 0x2a9628085369547) (w 0x15ac1b74aa7864a 0x37c52e4aa9880e 0x2ab6282853e9557 0x2aa2557c035088d)) (q (w 0x17cc4f94ab1867e 0x1d1a559c6d90daa 0x270e17f837f1386 0x2ad635c86530a4d) (w 0x1b5e36b864b0db1 0x276236cc03911d9 0x61c53e405980b2 0x96e0c4825a91db))) (q (q (w 0xd32301c59f0c05 0x167c2ff434d85d2 0xd2e174834a8bff 0xc6a1a4c2e90691) (w 0xb9c18b431b85ce 0xc661738318862f 0x6e20dbc187036d 0x167c30041b9830e)) (q (w 0x173e2ce85ce8c03 0x68a2e8c59d0ba1 0x19e449441a3830a 0x286e14a8a1a93b3) (w 0x16d2533c59f14cd 0x16542dd45b58b2a 0x16e62ca85b88b77 0x6ba2dbc5950b6d))))))) (q (q (q (q (q (q (w 0xb8c21041af8302 0xc0616f83008843 0xcba17fc2df05fd 0xb84199432f85c2) (w 0xcc617083308667 0x17a20c9c17f0325 0x165c2f345e98b2e 0x140e2cc85028bcf)) (q (w 0x274a0cac17f0329 0x19bc4d649d38cd2 0x287e3348a1e935b 0x28aa51bc177146d) (w 0x19cc5434a2b8cde 0x2a1e2a88aa694fb 0x2ad2553c10f04f1 0x7742e34ab58cd2))) (q (q (w 0x23e61c788f88b8f 0x14a2534c59714d1 0x1c14006417f82fe 0x1bf637e800c8a53) (w 0x752006c7030019 0x1cb40ea47038e56 0x75639881d48e0b 0xdfa395c75306fd)) (q (w 0x1d641bf472d8eaa 0x1d4e3ad837e8e63 0x10821bfc75d06fd 0x1dc428144218ec6) (w 0x1a5e3c486968a07 0x1caa381c7850e05 0x1e1c38f472b8f0a 0x1bf63c386fc8e3f)))) (q (q (q (w 0x1cb2382c7870e09 0x1e0c38a472d8f0e 0x1c863c187208e2b 0x1d323a3c7830e8d) (w 0x1e0c281474d8f06 0x363be800c8a07 0x1cc20eac77d03a9 0x1dbc38b47318efa)) (q (w 0x1c6e3b7871a8e2f 0x1d3a3a4c76f0e91 0x1dbc3b4474f8ede 0x14a63b785288eab) (w 0x1c923a9c76f0ea5 0x1d0c38747258e86 0x1c663a187188e1f 0x823a0c7430e81))) (q (q (w 0xe240104743909a 0xbae17580208713 0x82173c2e70041 0xb7401047599096) (w 0xba6174802085bb 0x82176c2ed0041 0xe3c01043838706 0x1d6e3fc8020871f)) (q (w 0x823aec8410041 0x20d401047639062 0x1dbe42c80208ed3 0x823b8c85d0041) (w 0x20e4010477d90a2 0x1e1642280208f07 0x823c3c83d0041 0x1e540104789902a))))) (q (q (q (q (w 0x863da80208f2b 0xe4200fc01f0721 0x541c847b58fb6 0x6e00d8390802b) (w 0x1d0a1c8c7eb0f69 0x62450d47438fd6 0x1d663f487588f6b 0xbb216ec7d905b9)) (q (w 0x60c28142ed8316 0x140e3e8875a8307 0x1d8a3adc7e50eb9 0x1f7c3b4475d8fba) (w 0x1da63f8876e8ec7 0x1df23b7c7f30ee1 0x1f843c147718fda 0x1e0e3f387848efb))) (q (q (w 0x1e223c2c7e30f0d 0x1e343ca47878faa 0x863d680208f13 0x99a3c6c38511f1) (w 0x5417547958c76 0x23dc2f887db8036 0x25bc13147eb884e 0x1fac26a87da8ff3)) (q (w 0x109c212859d0b86 0x1f6e33584450896 0xbaa3f5c06f1561 0x111422184270616) (w 0xaa43e548158cd6 0x93c4de4831854e 0x7c42a483584a2 0x20e646580150036)))) (q (q (q (w 0x15dc203830d06e1 0x21060878274907b 0x18c434e8243058d 0x19a42de86bf0d72) (w 0x100431348458af2 0x135400d484b8b7e 0x81435e484d899e 0x195442cc5cf10a3)) (q (w 0x19ac2228443074a 0x37c21d485d8896 0x3a407c850291f3 0x8dc2d38aa292df) (w 0x101c2c1836e937b 0x2ac615382d49437 0x16540f8839d12c5 0x208255bc5110a26))) (q (q (w 0x18a255cc817064a 0xb2a55dc56d0bd6 0x1a644dc86d5044e 0x131425f8752957b) (w 0x209c2eb8820957f 0x2b0e11b82d89583 0x2b164138559103d 0x2b1e45b855911b1)) (q (w 0x2b26439855d116d 0x2b2e2ac855f10c9 0x2b3645a855911ad 0x2b3e2a785591179) (w 0x2b4615482af0f61 0x13ca42cc8590d71 0x2b5626a8ad387ea 0x110c48f842705cd)))))) (q (q (q (q (q (w 0x11041d2885895af 0x2b6633589090d32 0x2b6e40b855d103d 0x2b7645a855d10e1) (w 0x2a8a56fc2af11c1 0xa9c4704aa38abe 0x2b8e2ea86c895c3 0x2ba572c24b04e9)) (q (w 0x1ab2573c219044a 0x26ea574c5110c66 0xd6a4ddc41b0832 0x8042e74aeb87c2) (w 0x2bbe4c5826495db 0x261a578c6990da9 0xf741bf4af3895a 0x16a43084af587aa))) (q (q (w 0x2be632a846495ef 0x184a57dc4af09d1 0xbb257ec5950b2e 0x1ddc2dd4aff8086) (w 0x95413a4b018ea6 0x2c1606a843a9607 0x13a2583c483086d 0x2c2e2418b09895a)) (q (w 0x2bea586c67d15e1 0x1a7435e4afb8906 0xadc0ea873e961f 0x121e2438b088e7f) (w 0x23fa584c4bb0d99 0x2c4e2548b11820a 0x1b0a58ac45f08ca 0x175c2994b17866a)))) (q (q (q (w 0x2e258dc5011633 0x18dc1394b1d810e 0x5400d876e963f 0x16943084b2191a6) (w 0x2c961ee84ec9647 0x143a593c5d70c21 0x1abc4664b298b4e 0x29e2595c5950b36)) (q (w 0x12445744b2d8d16 0x3542224ae98b4e 0xe9c01c8318965f 0x2cce2cd86ac9663) (w 0x1ac259ac2530c7d 0x19f436d4b378d1e 0x245e33989169673 0x10da59dc20f0d91))) (q (q (w 0x1b3259ec2e305be 0x1dcc2dc4b3f841e 0x7c41cc8b418e56 0x16545a04b438b2a) (w 0x82c58f8b3a9683 0x1cde3818736963f 0xfae1f5872b0ebd 0x1d7e33f833b08bd)) (q (w 0x26e25a2c1f10b71 0x1b7c5864b478dbe 0x2d2e10582789693 0x1aca599c5951665) (w 0xbec4ee4b4d83de 0xa7c59b4b4f8b62 0x2d460268536966f 0x2d4e107820b14c9))))) (q (q (q (q (w 0xed45aac3b90a65 0x2d460258b5096af 0x2d125acc6ff0e75 0x17ac3174b5b8732) (w 0x2d7e280850e96bb 0x2d861cd839f0a2d 0x195e13886570d79 0x16545a287350ef1)) (q (w 0x166c2cb86c6968b 0x2d9634986ca96c7 0x195a5b3c39f0a1d 0xcec29f46578cda) (w 0x2dae2f5856b16d3 0x1aba5b6c29905a9 0x18fa5b7c5b303de 0x2dce3538b718a12))) (q (q (w 0xb9a5baca0f0d5d 0x1aac28b4b77807e 0x2dee14f82d496f3 0x27162d989c516dd) (w 0x5400f801b0eb5 0x2d360f88b4c96df 0x1b5436d85eb0ded 0x2dfe211893e96fb)) (q (w 0x2e0633e85eb0a8d 0x11225c1c4a911c9 0x2dda5c2c4230202 0x12a42304b77830a) (w 0xe541cc89dc970f 0x2e1e18e8b869713 0x143a5c5c6890db5 0x1b225c6c5950b32)))) (q (q (q (w 0x1b7c4914b8f8d26 0xba25c9c66d1723 0xe644744b95803e 0x1ddc2db4b97872a) (w 0x1e042f34b998ea6 0x2e763a687569737 0x2e7e2b585eb0a81 0x7c00a801b0ef9)) (q (w 0x196429f4ba19122 0x15ac19d85eb08d2 0x23b432986da9747 0x17ac5c08ba30a7e) (w 0x258a5c0c33b0cfe 0x106421b4ba396ca 0x2e9e34e86c0974b 0x9d25c0c56b1701))) (q (q (w 0x108c3af4ba984a6 0x2eae19d836e8ebf 0xff441c4bad8ad6 0x17bc2a34baf87e2) (w 0x2ece00d8b769763 0x1d4a5dac0150631 0x2c1a5dbc4b7095a 0xb0c32b4b078832)) (q (w 0x234c00f8b209773 0x2eee24c84e89643 0x2ef623486590a89 0x2efe24885a713b9) (w 0x2e5619a833d1729 0x231c00f801b0ee1 0x2f0e07782e89783 0xdc25e2c4bb11fd)))))))) (q (q (q (q (q (q (q (w 0xab416d4bc7860e 0x25dc18d836c9793 0x14fc11181b69797 0x25dc2094bcd8a8a) (w 0xef41b74bcf86de 0xda25e7cbcf17a3 0x17fa5e9c36f006a 0x2c344dc8bd5844e)) (q (w 0x2f5e028836a961b 0x1dc18383ff06d5 0x2f6634588f480ef 0x174a5edc42b05d5) (w 0x2240ab45d38be2 0x2f7e2e1890897bb 0x13aa5f0c2cb0db5 0x64a5f1c355076a))) (q (q (w 0xf3c5f14be58e4a 0x8be11782d897c7 0x17a25f3cb4b05b1 0xb62501c1a91406) (w 0xc845aa4b5396a6 0xbcc2d8850e96ab 0x2fae59e883297d3 0x73a5f6c3a50631)) (q (w 0xc841aa4bef831a 0x2d5e5ab84ea97e3 0x1dda197c04f065d 0x1d262db82ff0e92) (w 0x2fce21c81f7005a 0x2fd62d882fb11d1 0x8e25fbc68d0d61 0x1940e747378e6e)))) (q (q (q (w 0x2fee0d4827297f3 0x14ca5fec1ad04ed 0x2d5c5ffc3b3075e 0x300618e835496af) (w 0x20ba601c77b0bd1 0x301617082df06aa 0x14da603c4b909d5 0x117a195c32b035a)) (q (w 0x7d40c94c0989ae 0x2dae33e8b6a9817 0x19d4523ca470a81 0x14f41e1834a981b) (w 0xf0422e83488a7b 0x32409c4c0f80be 0x304e0b986fa9823 0x13ea60ac63511c5))) (q (q (w 0x175c4a04c1787de 0xb340f082ce9833 0xb3e1e0834c859b 0x1ae260dc06f0a05) (w 0x12a42284c1d8dda 0x30862de86b8983f 0xd5a611c5a716e9 0x1541a54c2585ea)) (q (w 0x30a62d28522984f 0x18c2542c0531509 0xaa46114c2b8b7e 0x30b62d2850e9847) (w 0x30be40185591015 0x185a618c0550a05 0x1bc1754c3387ce 0x17641908532986b))))) (q (q (q (q (w 0x30de25d89728643 0x2bd261cc8e5101d 0x64c2768afb0e4a 0x43c4734c3b85fa) (w 0x1fec2ab8804987b 0x1be43a282fe987f 0x31062a9880a85ff 0x157c4054c43900a)) (q (w 0x39c0788502988b 0x5bc25a84ea988f 0x312e28285209893 0x291a626c42308c9) (w 0x313e33b85630a0a 0x1102628c1f51681 0xbd42894c538846 0x315e184844098ab))) (q (q (w 0x144262cc4070c61 0xb6a62dc5010a9a 0x10e262ec2ad169a 0x1fda62fc46d08e6) (w 0x1a2c31f4c618502 0x110401e844498c7 0x2cf2633c66518cb 0x131c22c4c698922)) (q (w 0x31ae06282dc88b3 0x31b617182e11221 0x27ec3644c6f906e 0x31c6126863e93f7) (w 0x304a639c2e505c6 0x43c22c4c758966 0x2cf222cc2e305c2 0x116442d4c77893e)))) (q (q (q (w 0x31ae07c8c6a88b3 0x110a63cc40709e5 0x111263dc0ff0616 0x283263ec4630c82) (w 0x31fe16f82e10abe 0x1454289860d1689 0x82c0f7829b04c2 0x5bc4db82d905aa)) (q (w 0x20cc41f88130876 0xb8c33586690cda 0xdd417282df0fae 0x5dc0ab460d90ae) (w 0xa643c98c81810e 0x5bc16c82d5046e 0x3543d9812b05ba 0x20cc5f5843b0926))) (q (q (w 0x1112641c2df05c6 0x11f46418c8598d6 0x75434b4c838c1a 0x32260b982d4990f) (w 0x2db43604c8b854e 0x20fc2ae850e991b 0xb9416f85a50b7a 0x6c411e81ce991f)) (q (w 0x4b416e81e900fa 0x1ecc42187f70256 0x20bc2a5854f031a 0x323c28785150926) (w 0x16f42e2883f17d6 0x32144198c8d0b4a 0x1834641884f02de 0xb9416f88490fb2)))))) (q (q (q (q (q (w 0x183642b847d08fe 0x1bb4641cb6d0d79 0x15642874c9188fe 0x9c2649c2e505be) (w 0xa9c0ce881301ee 0x4b409787b305ba 0x66c138412f852a 0x4c440980c5019e)) (q (w 0x301214ac13b054e 0xf34204882f0abe 0x5ec14a87b2992b 0x4bc3c98c9509ea) (w 0xb6416a82370fee 0x1694649883f16da 0x213c23d847f191a 0x215c306883b1922))) (q (q (w 0x1e4c64a84f4825f 0xa5623d816502d6 0x13e2648c47d1909 0x213c3768c97881a) (w 0x5940b58793052a 0x20ec42b847b025e 0x414231412f8c1a 0xa564208275106e)) (q (w 0x183623d824d08fa 0x204a64cc55d105d 0x4bc320866d0c1a 0x4be630885310ae) (w 0x183264dc5a71925 0x3264602460d8c82 0x5e427a83cd080e 0x20cc23d8c770f66)))) (q (q (q (w 0x20fc64d884f0ce6 0x4bc30688130ce2 0x1fda306cc6110a6 0x32764098c9984f6) (w 0x11ec23e8295049a 0x20bc2ab8c04993f 0x19fc3788843080e 0xf3463688370cfa)) (q (w 0x1ecc0bc84f709ea 0x214c352847b18ee 0x5e455087b298ef 0x324463b88329943) (w 0x3184097860d193e 0x31de08289028c1b 0x19044098c9f88c6 0x11ec23e8c91123e))) (q (q (w 0x20ec634883318de 0x3212097c12f0c1a 0xcdc29f460d8cd6 0x324633d85f7190b) (w 0x213c6498a31107d 0x109c17586df0b4a 0x1f6430686bd0d82 0xb5414c86990cd6)) (q (w 0x17ac368460d98d6 0x82c4d54ca38cf6 0x1a3c0b984e3169a 0x18fc16a82d304ca) (w 0xb8c12682a9136e 0x2c00288470fae 0xa743d9400585ca 0x2cc05b8705028a))))) (q (q (q (q (w 0x1e4c04a807f0e22 0xde427583cd014a 0x8b400488470fae 0x83404882d503de) (w 0x5bc16c812502c2 0xc545da40098fee 0x245c37b85f10622 0x204c36a86db151e)) (q (w 0xaa416e82970526 0x243442b80c91822 0x1a0442484230c1a 0x20ec0b782d50cfa) (w 0x18fc1058c868017 0x204c12689b70536 0x2c4198c691932 0x216c16c82d503de))) (q (q (w 0x5bc00484a90976 0xb9442387d705c6 0x2cd2005c83b06fa 0x24617282e30512) (w 0x4bc636800b106d 0x1a2c269885a8017 0x93442b863f052a 0x111440986410cd6)) (q (w 0xb8c2118c6b123e 0x239442d409585ca 0x49625484d3014b 0x213c3768c8f0d71) (w 0x210c2ab85330bae 0x192c33e867f10b6 0x13d20a2c2e505c2 0x12a46028161879a)))) (q (q (q (w 0x215c650855711ca 0x19fc0a2885b1086 0x51641786410cfa 0x23ea106c4d1149d) (w 0x4cc00a82898116 0x20fa14ac84905ba 0x1a242ae865f0a0a 0x12a403286cb06ae)) (q (w 0x32406784630246 0x2c54106834b052a 0x33e41782df05c2 0x117c064820d0529) (w 0x20fa306c4d3153a 0x215c1ab86690aba 0x118c091812500ca 0x33c10682950192))) (q (q (w 0xb84306885b162a 0x20cc0a2882f05be 0x19b440940cf812a 0x215c231897f1562) (w 0x2b7c14782970192 0x5e43d981350266 0x20cc0a280cf02ca 0x5e409940cf812a)) (q (w 0x1836561884e824b 0x13d43c983f502d6 0xa5447d84d1010e 0x10ac17581250266) (w 0xb8c58287d9019e 0x33e04a883305be 0x1c4626883ef09e9 0xb7409980f10529))))))) (q (q (q (q (q (q (w 0x19fc5b442958e22 0x48c04287f6922f 0x33c14a80c50192 0x20fc649884e852b) (w 0x1afc33485a50b86 0x1832278c4f112fe 0x215c27884f30dda 0x216c00f8ca107f6)) (q (w 0xa3c14b8a9d08ce 0x4d43c980d10192 0x5940bc817d024a 0x25441980cf052a) (w 0xb8422a40959092 0x93463140cf85c6 0x1b9c409885710b6 0x1fdc427827b0dda))) (q (q (w 0x34617282e30abe 0x4bc005809518dd 0x7c00a82dc8017 0x2662097c3f5012b) (w 0xa56126813581be 0x1192278cadf0f65 0x8040d1460d8cfe 0x26ae184844292ff)) (q (w 0x24fa527c49317d5 0x1004097493f8cfe 0x2d361848446825f 0xdb25f5c5651799) (w 0x19ac3604c118676 0xb8c344863e98d7 0x15645a24c8785ca 0x144c28a809103de)))) (q (q (q (w 0xb7c3eb82d905aa 0x1cfa1bac37505ca 0xb5458f809103de 0x182c366409185b2) (w 0x323e63088528a2b 0xfdc27d400b8016 0x118c1e084649943 0x329e33c8462994b)) (q (w 0x1a1a654c9a508c5 0x19842224cab8cee 0x32be1548262995b 0x8e2658c2470171) (w 0xd0436147398e72 0x18fc12688129967 0x32de0b789ee996b 0x25da65cc16f09d1))) (q (q (w 0x4ba65dc33b0ade 0x241441b412f9092 0x32f625480a509a6 0x32fe33b85690d0d) (w 0x118a655c5631955 0x2832660c45f00be 0x1182661c2df05c2 0x108c6604cc58686)) (q (w 0x2c6442d4cc78cf2 0x10a400d4b19909e 0x25dc2328461077a 0x14c02e867906de) (w 0x19e4377868680a7 0x332e2de85209993 0x13da666c05d08c9 0x9b42904ccf82f2))))) (q (q (q (q (w 0x193c28c868699a3 0xc62669c44b0886 0x6a66ac5bd0b86 0x13f423d83bd0802) (w 0x2f5436a4cd789ee 0x12cc4724cd98da2 0x337606a826499b7 0x250a5a6c66f1699)) (q (w 0x33862118cdf8cd6 0x11fe34e847f026d 0x1112671c4bb0011 0x108c672c66b01ea) (w 0x10ec06a812299cf 0x33ae671885a99d3 0x33a616f82e319d1 0x22099c47b0265))) (q (q (w 0x33b648680098952 0x1182677c1150846 0x31fc417833d0012 0x31a442b86df109e) (w 0x33ac6778833022a 0x214c0058c6d106e 0x33b442d400998c2 0x338e211811519c6)) (q (w 0x51c674806d0505 0x33ae630800b0586 0xd1c287854f1085 0x19043348465107e) (w 0x216a676c2e505be 0x1a2434c8cc1134a 0x169467686bd0c96 0x19544bc49a58d7e)))) (q (q (q (w 0x2c08a8ceb134a 0x124c3d98c6110a6 0x20cc6348857167a 0x26004800b19c6) (w 0x11124bcc06d0fed 0x2463749a588fa 0x2cf614781308013 0x4dc163847d123d)) (q (w 0x1af435c828f040a 0x116209bc66b08fe 0x5c09b847f8dc2 0x4de004883b0016) (w 0x2cf2610c6691841 0x253c22c4b3d802e 0x37c409866d167a 0x251441d88330f66))) (q (q (w 0x2c16f81371066 0x12a427b41378012 0x5e417182e108a2 0x11fc004883b026e) (w 0x2a2209bc0091076 0x116619f85050366 0x20fa23fc6550d79 0x242544c5c91926)) (q (w 0x3302048c8470fae 0x335a59ec64b0caa 0x2a4435f4c938dda 0x2a262d28a889523) (w 0x191c232805519d1 0x45454486c10c82 0xa5c4198c93109e 0x4e400d8ce7051e)))))) (q (q (q (q (q (w 0x11ec2688133024a 0x2c62099c0171092 0x49427b8c930dc2 0x5c172884905c2) (w 0x20bc1a388430aae 0xa5e08a8461067a 0x204c3d980d51335 0x20cc48f8ce5134a)) (q (w 0x11f46608641028a 0x4cc230833d052e 0x2c09b8837022a 0x2441d8c6110a6) (w 0x20cc48f8cb48267 0x216c19e868b028a 0x454660890d152a 0x215c63782e505c6))) (q (q (w 0x4de23d847d10a6 0x41408a80cf106d 0x204c568899c819f 0x35441980fb01ea) (w 0x33c4bc812319d2 0x215c09b8017024a 0x20ec0058c610266 0xacc3d940098012)) (q (w 0x33e1fd84f48017 0x4961fd830506d5 0x1bb437380a510ad 0x29627a84fd0952) (w 0x26aa097c01b025d 0x260400d413381f6 0x134c279413788ce 0xa5e2138444828b)))) (q (q (q (w 0xb6a04ac01b0129 0x2124097447d82e2 0x212404a412f87ea 0x25e610c862c812b) (w 0x20f24c0c1151989 0x49409b483d80f6 0x4960378115067a 0x174209bc57d0fed)) (q (w 0x109c5a649a5840e 0x2c6628285249513 0x48a5a6c4cd1311 0xb841ab4c9380ca) (w 0x19a453f4cb585be 0xb7c1718b0494ff 0x10040524b059066 0x13dc65e8856998b))) (q (q (w 0x20fc29180d10b7a 0x23c2ae854b006e 0x10344178c050db2 0x54410183cd080e) (w 0x5e40a78cc5014a 0xb8c21d80df0f66 0x20cc409800905be 0xb4a047cc99160a)) (q (w 0x30163c980d1846e 0x20dc26684d10129 0x325427a84a908a2 0x325617182e1180a) (w 0xa6464a80891809 0x1ecc0bc814f02a2 0xb7c171843b01be 0x2c1441988130012))))) (q (q (q (q (w 0x23e047884f1932 0x23e616f82e311f1 0x53c14c83a71929 0x2407a844302a2) (w 0x2b0c3c94b05811e 0x2c16582816502f6 0x12a42668451106d 0xb8463986890902)) (q (w 0x4bc212800905c6 0x204c0bc8cc5014a 0x23c582884f1932 0x133c34f8480811f) (w 0xef41df86d6814b 0x23c57087b2825f 0x318a047cc991026 0xdba582c2e505c6))) (q (q (w 0x321c3604c63810a 0x110432a86b8992b 0x32f633583a10746 0x151a662c07b06d5) (w 0x323a66bc67f0676 0xab44fa408f811e 0x8dc1f2861493eb 0x338e2148cc0991f)) (q (w 0x1512674c42b127d 0xcec33c8bcd00a6 0x12a436640538ade 0x33b6082827499d7) (w 0x101620280890171 0x1cde42387d70e6d 0x18a2677c18d0a45 0x5cc16c4cf18bea)))) (q (q (q (w 0xcdc1b74cf3845a 0x34c037838899eb 0x11941de865106de 0xb7267bc33508c2) (w 0xb7267cc1150226 0x33e423280d3067a 0x63c5014cfb8012 0x144c3478aa50a66)) (q (w 0xb842a78b050c7e 0x211c3eb82e306f2 0x214c64d82e505be 0x20ea1bcc24d18c2) (w 0x268a002c08f000a 0x1bc16e49a381f2 0x13c60bb84f09407 0x33ea64dc34b08bd))) (q (q (w 0x110c222830b0c92 0x2c4ce46498846 0x31a441980d501ea 0x20ec42b8c991026) (w 0x14228400b811e 0x210c33d8649106e 0xb84184883f06f2 0x934582885b05c6)) (q (w 0x31a4419800b0886 0x20ec42b8c991026 0x33b40914005811e 0xf8c3c984f1160b) (w 0x20bc65a835500ca 0x93416f82e1000a 0x3264409808f1076 0x1502002c00b10ae))))))))) (q (q (q (q (q (q (q (q (w 0x216c33d85eb148a 0x210c41f868b0a0a 0x155c2ae8c73109e 0x215c64c881318fe) (w 0x3184429808f1076 0xb72002c0050a96 0x3e40748cf912fa 0x108c002882f0c92)) (q (w 0x20ec42b8c691066 0xde441f400b811e 0x19fc22088430612 0x20cc211800b0c82) (w 0x215c64c881318d2 0x14417808f1076 0x153c287400598de 0x9ca005c2e505be))) (q (q (w 0x186c2a38379834a 0x20bc042833b175a 0x15642ae867f109e 0x143c3fb88430a96) (w 0x20dc17282df0016 0x3184429824d18da 0x5bc16a400b8b4a 0x1afc324c29909e3)) (q (w 0x23c41d86df10af 0x19ac64a497d800a 0xdd2634c24d000a 0x26dc21d821304c2) (w 0x12ec0b786cd05aa 0xb7c1718c691066 0x14352808f1076 0x214c005897d10b6)))) (q (q (q (w 0x7b439b437598c2 0xb4c131817518d3 0x1a4c162820905aa 0x1f6451d8c730f66) (w 0x14047883b1092 0x25f442d8605049a 0x2e1ba82990016 0x19ac2118cdd0889)) (q (w 0xdd414c800b1066 0x9346368837000a 0x2452981508017 0x2145298b0486eb) (w 0x10ec41780d504c2 0x1ecc67388331986 0x156428987f71916 0xb8c126800b109e))) (q (q (w 0x23c41d82e505be 0x214c6368837000a 0x24442d400b98c2 0x2e0058c9c8123) (w 0x23c41d842f149d 0x293e07d896c9477 0x242005c00b107d 0xb0c0a88b9302ca)) (q (w 0x28ec21d87b301aa 0xb8c12e8a4f1066 0x20dc352800905be 0x14005866918da) (w 0x82c6344091909e 0x32344db817505a6 0x1b04349829904c6 0x25f46398c8710b6))))) (q (q (q (q (w 0x20ec0488813049a 0x213c2de8669011e 0x314a048c0050016 0x21c67d483f8612) (w 0x1494326865b180a 0x98c529818d029e 0x93409b80090532 0x10ec06a88f90f66)) (q (w 0x20bc41f883305be 0x23c41d809118fe 0x143348c6110a6 0xb8c63688370016) (w 0x1a5c11781d4909f 0xa6c15287930d8a 0xdd40b281770dea 0x1f5c42781510d7a))) (q (q (w 0x1a94004837d108e 0x1ecc63986890c0a 0xb7c21d80d511f2 0x31fc417883f1066) (w 0x214c047883b0122 0x2c002866918c2 0x32741718c6d106e 0x25426b890c83ab)) (q (w 0x3542eb8cf710b6 0x210c2a9843b0a66 0xc341828cf9127e 0xb8c3ec82e103aa) (w 0x4dc00482e505be 0x31fc417883f1066 0x214c047883b0122 0x2c002866918c2)))) (q (q (q (w 0x1182004cc6d106e 0x2e5404a806f17a2 0xc341828cf905ba 0x2c09b88490fb2) (w 0x20ec0488c7f105e 0x10ac6308853011e 0x31b441b80090852 0xdb403d8a0283ab)) (q (w 0x147c2e48095066a 0x1964215842903aa 0x31fc41781370012 0x20dc00586690122) (w 0x3184429800518da 0x118a002c08f1076 0x25fc28f40098852 0x2e32386590a4a))) (q (q (w 0x2a22047c40706e1 0x19a449c409181d2 0x4de376895c812b 0x1a642de86df0d71) (w 0x2141b841d58cd2 0xdf6335844086eb 0x1afa34bc6e11211 0x5a45dd4793851a)) (q (w 0x1f5e25484f48f67 0xc6a0ffc1ff0345 0x211e1b48bd3074a 0x1b9c1c083f50ba5) (w 0x5400f87628ba7 0x2f6a427c87f0036 0x19fc2308463068e 0x39c078876291f3)))))) (q (q (q (q (q (w 0x25f610e86009273 0xb142f7823d0c51 0x19ec29f497f8d7e 0x150c33f83489407) (w 0x11b41bf4a3b8a82 0x19fc5bf4a89873e 0x17ac33d854696ff 0x2f4601f81a29777)) (q (w 0x194c290870103fa 0x1ba42de895d0d72 0xc862aa83208e03 0x2e9e0f482c5174d) (w 0x2f6e06d80e10e0d 0x2d32602c4911421 0xfec00d4b4d8852 0x157c45e4c6187de))) (q (q (w 0xa340f44c698aae 0x31be35e86b9040a 0x2f0646380151781 0x20fa41ac83504c9) (w 0x10a4604483f8cde 0x5b42754c098cfa 0x1aca63fc3e318e7 0x321e158826303ea)) (q (w 0x32560eb81e10591 0x44413b804f08a9 0x32761d783309933 0x2da65ac2af05a9) (w 0x1f3a661c40d02fa 0x67c50f47cf84f6 0x17ac33d8a26833f 0x33e614c86c099ef)))) (q (q (q (w 0x33ee30b82db0b4a 0x33f611b83e702ea 0xd525b4c50516d1 0x1cc42104cff873a) (w 0x340e248890a9a03 0x28ea5d8c1b11761 0xd22682c5430776 0x147a683c5410786)) (q (w 0x17ac6064d098746 0xea410385ce981b 0x2c962478b249a17 0x1112686c0850245) (w 0x13f223fc66b08fe 0xf342754d0f877a 0x3032689c4a91a23 0xc741b64c0d8ad2))) (q (q (w 0x1f4c0c089b69a2b 0x44c67441818f9e 0x1f4e01f83168f9f 0x33a62e184010c61) (w 0x25d268bc17d192d 0x19bc5984d198846 0x2cc622281570886 0xb940c14d1b8532)) (q (w 0xb961d489a48307 0x25b24d2c60f16b5 0x108c653496d8cca 0x329e36f8cf696b7) (w 0x2b52527c673149d 0x19cc5c24ad58dce 0x2a962a78aa4970b 0x315a523c677148d))))) (q (q (q (q (w 0x16545444cf78cde 0x2ec62b68bb09513 0x26f258dc54d1635 0x183c5a149bd8ab6) (w 0x2fd624d8bf49687 0x174a117c16b045d 0x1b9c3ed45d3871a 0x2b663708ad88fb7)) (q (w 0x2c0256bc0fb15ad 0x19f45864b018b2a 0x2ca62ac8b28961b 0x2712380c6630e01) (w 0x8d45e449c583da 0x2df633d8b7c9793 0x151a4bfc56d12fd 0x2d3a2a1c5430c9a))) (q (q (w 0xe5c5c445478936 0x1c062ba8700969f 0x2f2a5c4c49b172d 0xdfa5cbc36d007a) (w 0x2eca68ec483091e 0x342c0ab4bb3803e 0x99a690c6bf1a3f 0x60417f4d238322)) (q (w 0x349637089b885ff 0x25c264bc6e7192d 0xe9435f4d278d36 0x8e439b8b589a53) (w 0xa1c13947378302 0x83c4eb853496b3 0x34ae192853293af 0x22bc5b74d2d8a02)))) (q (q (q (w 0x171416086be96df 0x34be2698d168583 0x34c608a81130edd 0x2f0a699c32508a9) (w 0x11a2081c4450206 0x10da5e1c67d0852 0x38a502c49b140a 0x34d60c086f90e26)) (q (w 0x34de25d84b51131 0x2b2c458855d10d9 0x43c26389949a73 0x34ee2ea822a932b) (w 0x144c28781f50b71 0x343c27b4d3d8c72 0x4240888d349a1f 0x19f426984689a7f))) (q (q (w 0x350e20084f89a83 0x351610582130c29 0x184430a81f11601 0x17403084609a8f) (w 0x14402a84609a93 0xe742d589629a97 0x35360c085130a22 0x353e33f833b14c5)) (q (w 0xcc26a8c8fd0d91 0x130c4b14d538ea2 0xd526aac181097a 0xfdc00a4d578aba) (w 0x172c35c4d598806 0xe5c2744d5b90b2 0x1ba44934d5d89d6 0x60453449278cf2))))))) (q (q (q (q (q (q (w 0x2ade0c08ab694d3 0x3237cc1810df1 0x60437e400d8302 0x26ee0c089ba8dfb) (w 0x1bfa383c1810e0d 0x60429446ff8302 0x1cce0c087328a53 0x1cba39ac1810e69)) (q (w 0x604381472f8302 0x1c160c087048e07 0x258a5d1c1811745 0x60439f49638302) (w 0x2d160c08b448e7f 0x2f6a41ac1811069 0x178445e41818302 0x3c442a4bdb8bba))) (q (q (w 0x1ca40d74d5f81ce 0x1cc43b347298a52 0x2da62b28b689ac3 0x258a6b1c5290e65) (w 0x1c8a6b2c3eb0466 0xf8430a4d678a52 0x35ae25986cc9ad3 0x7c00a801b0f09)) (q (w 0xff43134d6d9142 0x1c1c1bf4d6f8b86 0x35ce0d489b69ae3 0x35d6103820502ad) (w 0x48a503c187140d 0x128a6bbc1151a96 0x1182251c72b0eca 0x5fa3b2c8f90696)))) (q (q (q (w 0x5fe13182650056 0x177436383b10c21 0x75c0f082c69af3 0x35f60c782629af7) (w 0x19fc0d983470a89 0x360605e8d349aff 0x360e25884ab0ead 0x28ba2f3c20f0bcd)) (q (w 0x13d26c2c49f01be 0xbc46b84d878746 0x362e2488cb89b13 0x363618580f90885) (w 0xc2c221803106d5 0x363e1778c008063 0x15026c8c0d512ad 0x18429f4d938ac2))) (q (q (w 0x1d341984d958a82 0x19bc28f43318eae 0x365e2d0859d0612 0x1b2447284c114d1) (w 0x331c2118c9a9b33 0x16bc4b14d9b8cf2 0x367e19283549b3b 0x22426a9c7071aa5)) (q (w 0x31ac4674da1932a 0x36960c685209b47 0x2f462908bd10a3d 0x20226d3c0d51339) (w 0x59c16c4da9839a 0xf406282e89b57 0x3c407382e8807b 0x1ae26d6c1770246))))) (q (q (q (q (w 0x36be2ce85a30cd6 0x78c45781970a41 0x65e2d0859d03ce 0x20226d8ca2104e5) (w 0x36844694db3837e 0x36cc2a0867b0cfe 0x20240e685a10b3e 0x36ce211837c9b43)) (q (w 0x36d6335842318c9 0x368a6dbc16f135d 0x16742d182990552 0x36e648288249b47) (w 0x233c6ddc6690d81 0x16742d182990552 0x48c02f834c9b7b 0x2ac03f831706de))) (q (q (w 0x1f140ab86d9010e 0xb244a28d8501aa 0x19a4177887f119e 0x71429085230cde) (w 0x11346de82db02ca 0xe341c381e703ba 0x97411685a10b3a 0x134c3784dbd9b42)) (q (w 0x2ac27a84fd048e 0x1f1445081570db2 0x2bbc6c28c0501aa 0xbbc43f88cf0592) (w 0x1484291866f0cd2 0x77416d8165038a 0x8b42d0859d03ce 0x7142904dbf84ba)))) (q (q (q (w 0x36fc15488cf0cd2 0x16842ce8dbd1122 0x185c4634dbd8d02 0x36fe11683cd0c4a) (w 0x2d5a6e0c261087d 0x370e6d088bb02de 0x2d042ed81ab14c9 0x21242c989631376)) (q (w 0x23d446341ab8832 0x228437086ed11a6 0xe7c35f81ab1b86 0x64421d843f0c6a) (w 0x1674289850f04c2 0x368445d85010a9e 0x233c14d82a50532 0x6ae6d1887f0552))) (q (q (w 0x924204808306e1 0x78c0ee86bf0dda 0x120c4fe4a658b3a 0x17642ed80d51a9a) (w 0x2ac498850d02ae 0xdc41e68dbf015a 0x77446382490106 0x8b4424859303c6)) (q (w 0x368445d85010a9e 0x2ae17a886b05de 0x2c2c18e8a690a65 0x1e8c469836902ea) (w 0x2ac12386df0c4a 0x153c424859d0d7e 0xbbc6d088bb0a02 0x228417a886b05f6)))))) (q (q (q (q (q (w 0xbbc17a886b14ca 0x1f14467887f0356 0xa94154829b1b46 0x36f44578299054e) (w 0x168c26986da8157 0x2ac16940ad8b3e 0x19c40cb40ab845a 0xac0c94197915e)) (q (w 0x2ac13d88248357 0x7cc0fb85108157 0x22bc6cb886a83bb 0xb4a124c54f0aae) (w 0xa9439a46258552 0x23ac47149fd8536 0x2ac14088ca94cb 0x365e040836e8157))) (q (q (w 0x148264dccc11935 0xab44b14da18cde 0xcb40888a6a9b7b 0x2ae055880894d7) (w 0x1ab26dfc0e70e85 0x2a026e1c68d0912 0x16742d182990552 0x119461381229503)) (q (w 0x2ae6d480aa984f 0x79c0f182cb0159 0x18466640ad8cfa 0x36a639a8780999b) (w 0x98a6e2c0610695 0x176c4b14dc7831a 0x372e14088089b93 0x9a26e6c68b0d5d)))) (q (q (q (w 0x1fc3d14dcf831a 0x16ac2d489629ba3 0x16742d186b89ba7 0x375e17784429bab) (w 0x149a6ecc2f50875 0x302c2874ddb831a 0x17843634c0b8a26 0x12245d24ddd896e)) (q (w 0xac05e8d629bbf 0x378e38187729bc3 0xf641798b6709d9 0x19b416186c085e7) (w 0x13d26f2c59d0b46 0x37944124de78812 0x11b43564de58f8a 0xa843574de98d1a))) (q (q (w 0xaac6f24deb8d1e 0x9437f4de5854a 0x37be11a82d29bdb 0xbbc4a24df1855a) (w 0x37d624784ec9be7 0xa6c6fbc23112c5 0x19a42934df9854a 0x1c1a6fdc5a10b3a)) (q (w 0x1c143934dfd809e 0xec41da83549bff 0x37fe6ff81ae9c03 0x29bc47a4e038bbe) (w 0x38160b882d494df 0x2812703c27b1011 0x2b0c3d14e09882e 0x23d2705c16502fa))))) (q (q (q (q (w 0x37440914e0d8d26 0x267416980d5046e 0x37461268275020a 0x12a458d8e030d99) (w 0x2c5423188af063a 0x1b0432086470cd2 0x374414c8de50536 0x4142ce85930b46)) (q (w 0x26dc12682750096 0x20247058e07104a 0x374614c8da6962b 0x1afc3208647184e) (w 0x20240bc8dd50ada 0x101c43f81350f8a 0x1bb4314862d1b5e 0x9d40828b15118e))) (q (q (w 0x233c4ca8891049a 0x2ac2ce838d0b3e 0x2c564508e07104a 0x128a6d7c0350885) (w 0x2a24025813f0302 0x1b2416a83b908da 0x26dc472899d04ea 0x1abc487839f049a)) (q (w 0x164c58a868b0552 0x2c5670388251092 0x36e2518c0ff1461 0x2b44484db99c0e) (w 0x228458a88d31b72 0x22863198534815b 0x2d5a58ac3b312c5 0x24044204dd58c72)))) (q (q (q (w 0x380e25a8de5821e 0x29aa705c1110dfd 0x5bc0564a6b835a 0x1e8a708c2d51c1f) (w 0x2b40b281751342 0x384e70388249343 0x16742d186470d81 0x6342c181ce9c2b)) (q (w 0x255c54086f5034a 0x1194320867d136e 0x372c26f80ab067a 0x16e2540c06d015a) (w 0xf3c3ba872f1a8a 0x106c4dd850f0dfe 0x348c21d848f0c72 0x37ec45782f513ce))) (q (q (w 0x9344db8957031a 0x10c540886b062e 0x3c40738e150e86 0x21242c9838701aa) (w 0xa9414c8db91122 0x1f1415488cf0536 0x2b46d1887f054e 0x8bc1eb8962870f)) (q (w 0x35740bb84830f46 0x268409184e909d6 0x2b44248593010a 0xf3c10589628e87) (w 0x13ac6ae82d90906 0x2b4424859309d2 0x1d0c43589b71c1e 0x1f1414d82a5070e)))))))) (q (q (q (q (q (q (q (w 0x38446d1887f054e 0x384c63b88091c26 0x1d0e17a8936870f 0x27923d1c0f11b7d) (w 0x2ce2467c1350c7a 0x36e4448859f0b46 0x12ec46983870952 0x2b40f381e30596)) (q (w 0x380c44841e3870e 0x156446341e7815a 0x20941e681970c56 0x5cc24988cf09da) (w 0x152c055859d0b3e 0x2b46e588cb03c6 0x1b45f740ad9012 0x2ac06a87a312ae))) (q (q (w 0x1bfa0cbc1e30a96 0x1cbc083838781c2 0x2fec0f7829b12ae 0x22ec16c82d5031a) (w 0x21448b89a1039e 0x21242d085930b3e 0x9340f1854b0156 0x6940cb89030096)) (q (w 0x79c13d8825136e 0x2ae40480ad0f8a 0x155c45d8d7f1475 0x26dc0d280ab10d6) (w 0x20240f3827b104a 0x152c2d0838d0b3e 0x31dc6e588cb03c6 0x6f2055ce07104a)))) (q (q (q (w 0x21ac2ae88af0cde 0x79c6bf89171476 0x21fc12488bb1012 0x232c0f1854b0156) (w 0xe342ce85a11b96 0xec430a40ab8b3e 0x1b8457840ad8772 0xbec5b38436832f)) (q (w 0x78e3768bb8837b 0x25020f3c4710c7d 0x130c2288249876e 0x1cc43b384a4871b) (w 0xdee1bd84a48b27 0x2fda2cecc9d08a1 0x16cc357459f8912 0x168e25a88008b43))) (q (q (w 0x23123b3c68f0d5d 0x19ec5f547a38c22 0x12f440288110a0a 0xbfc4e18043065a) (w 0x200c40387f70ff6 0x185a196c3b5063a 0xe5427647c5846e 0xa940c782689013)) (q (w 0x168615685a0904b 0xda2424c6ed12b5 0x18c2435c56b080e 0x150a43fc5bd0aee) (w 0xa7c3b348919326 0x22ee2b58bba915f 0x231e1d783b70c21 0x1b2c1db869106fd))))) (q (q (q (q (w 0x15dc1b448cb8d9a 0x177c36648cf880e 0x17ac2828a0291a7 0x5e44ad49178ac2) (w 0x126c2448756926f 0x16f42bb85229343 0xdee1b9837a93cb 0x209a51dc1590515)) (q (w 0x20b440f882b03aa 0xa646e78ab49503 0x259259cc5bd12ba 0x193455989b9051a) (w 0x279428f818503fa 0x29fc2de86690aee 0x185a4b2c0ab0d32 0xdc0ff49e5873a))) (q (q (w 0xdfa0ffc527006f 0x11524f2caf513ca 0x42422a410d821a 0x14142f58d929567) (w 0x1bb44134b678cf6 0x194c28f4bb9903a 0x19ec2fc8d2497d7 0x32762b0851e97df)) (q (w 0xb526c9c1091605 0x32720a0c141027e 0x209c3348c9d8a0a 0x368e40f88211232) (w 0xb120f4c0ab03d1 0x2ac15c42c58156 0x26fe05589be8573 0x5215dc0ab0575)))) (q (q (q (w 0x2ac00d40158156 0x7e055801e8037 0x2ed2426c0ab1099 0x2ac5ca4bb58156) (w 0x4960558124972b 0x14a637c0ab18dd 0x2ac4bf40538156 0x31860558c6092ff)) (q (w 0x35625d3c0ab174d 0x2ac5d94d598156 0x2ae0558a069767 0x1c1c0b9880906fd) (w 0x202601680051a6a 0x1fcc3f68b670fcd 0x2cd2503c1870fca 0x543c34b358d1e))) (q (q (w 0x36fe0028d3e9b73 0x1b041d48d750b9d 0x1da21d4c1571726 0x19b41d44b93803e) (w 0x1e0a1d4c2c30d32 0x372e00a801f0036 0x32626e7c57306d1 0x160c0474dfb849a)) (q (w 0x6c6dc4e07810a 0x17042904e0f803e 0x148a708c5790332 0x384e2bc81990b82) (w 0x385600a801f0a05 0x19a4692861b1a41 0x1a6435e86bf0c82 0x4445a54d2189f2)))))) (q (q (q (q (q (w 0x385e6c982d90dfe 0x38a70cc2530e69 0x21c0204e1b9b26 0x387e15486b29c3b) (w 0x386a710c63704c5 0x1c661bf8adf0e32 0x364c69a804f04f1 0x167c1578d3f08aa)) (q (w 0x37f422a47198e32 0xdfc0878aa71b26 0x382431b88409bfb 0x1c6626287189c47) (w 0x10dc016825d000a 0x3896711890b082e 0x203a58cc5671631 0x2e4a712ce2504f6))) (q (q (w 0x5fa5c9c0150036 0xaa464382630a1a 0x36c6fd824d1c3e 0x1c6420b84370872) (w 0x10e421b802d000a 0xb4a38cce23082e 0x98c0bf8e2383da 0xa6c15287329c4f)) (q (w 0x1c64482882a9c53 0xabc3d747199c4a 0x38ae71086b09c4b 0x21450d4e2d8a1a) (w 0x15e42de85229437 0xb6c0f68ab69c5f 0x18ec129896303ba 0x36470b88091932)))) (q (q (q (w 0xb412e8e1b02e6 0x1c5425584b11216 0x105c21b82fb1b06 0x13c4044ab7800a) (w 0x34fc22a8d9304f2 0x12ac258800504ba 0x242c20b8437005a 0x270c19384549933)) (q (w 0x13b440483950222 0x97464c817301b2 0xb425584b1000a 0x2adc4858417086e) (w 0x131425f8dfc8957 0xbf400284170963 0x140428944bf85f6 0x5f42068cb09013))) (q (q (w 0x105c25f84369217 0xcb408682fe897f 0x5f420484fa821b 0xe7430b82370f1e) (w 0x2594405810d072a 0xbbc00284a90ff6 0x16ea086c6e11006 0x17543088615046a)) (q (w 0x20143ba867b1a4a 0xd4419383250dfe 0x1440589130d4a 0xa64470432785e2) (w 0x4341938a7f065b 0x1b844b887af01b2 0x204440088030d32 0x9ec01684a9082e))))) (q (q (q (q (w 0x12ac25f8439086e 0x115206cc719082e 0x12c2086c1051a2a 0x241420b881f05f6) (w 0x10e421b802d000a 0x205a193c41701b2 0xbc4413831d119e 0x43c2588ac308aa)) (q (w 0x140b2817d0f22 0x10e421b802d05de 0x12d440e8327082e 0x434686439581b2) (w 0x12c2255c0850afa 0xe54255881705e2 0xbbc06a80050fea 0x36421c8437005a))) (q (q (w 0x3664828327082e 0x1afa193c9051059 0x160c62c4395858a 0xb4c35586128957) (w 0x12c64b18b4b0426 0x1cca25fc27b1001 0x2afc16a822f055a 0x12fa38cc16b0936)) (q (w 0x37c425844bf896a 0x1c643c78c971016 0x12a4553884104a6 0x43c24d84c508da) (w 0x12c624f87af02f2 0x1c66338819b1631 0x1406c827b0961 0x23843d744b1897e)))) (q (q (q (w 0x253c4b8829912cb 0x203c34c866d0dc2 0x12c625f84b104f6 0xdfc6f88d451c31) (w 0x209c2628aa71082 0x13dc27a86e7079a 0x126c40e87b102f2 0x11b42548491093e)) (q (w 0x366258881301b2 0x12fe25884b51039 0x115455c831d1435 0x43c56188271946) (w 0x105c0b2817d0f22 0xb1469044c58fea 0xbdc21d49718dc2 0x1b8426284f6956f))) (q (q (w 0x3644158699097e 0x7a206cc4b10952 0x362258c23d0486 0x1b8427b40d9920a) (w 0x1e3c6f387fa897f 0x36413d8810898b 0x1b4206cc0d9064e 0x160c1b64abf8786)) (q (w 0x316610e82ba9697 0x8206cc0d91879 0x326600a801f0036 0xb62658c07f0245) (w 0xbbc7034d15845a 0x101c2c1862e9a43 0x35f61528d7c9a7f 0x1e2a4b8cbef12e1))))))) (q (q (q (q (q (q (w 0x38525f7c17902fa 0x8c416c4d838036 0x6342d285109b27 0x38562d285169bfb) (w 0x9c26c4c2f71b11 0x177c36442b98572 0x386600080e29c2f 0x6f216bc1dd05ad)) (q (w 0x265406c4e1b8a02 0x1bb41fa84f881b3 0x38ce2ef86129c63 0x15e42de866917d5) (w 0x5e46864e359842 0x9940f981949c6f 0xe5c1aa4e3984ce 0x201c13d8822872f))) (q (q (w 0x105c6384e3b81b2 0x38ec06c85990b36 0x341e683854481b3 0x10271dca670a81) (w 0x38fe2918e3d85ca 0x164a720c5a7104d 0x1b744914e438736 0x391637586bc9247)) (q (w 0x150250fc199143d 0x100c41c4e478bde 0x5d45044e4987ee 0x12d625a8cb89413) (w 0x392e376840d09f9 0x1482726c6ed1841 0x7a2727c5bd0af2 0x283c4ff4e518b96)))) (q (q (q (w 0x1b242ea854093ff 0x395659d8e329ca7 0x10e26a9c04f1aa5 0x6a429a4e578922) (w 0x16b46ce4e598bb6 0x396e0be87909b3b 0x397620487c50f21 0x10da6a6c6331a99)) (q (w 0x1b943434e5f882e 0x89c1624e618cea 0x39960ce83169cc7 0x399e2fb867b1a49) (w 0x39a62df83050a45 0x39ae0f480ab1c8d 0x38ca736ca0b1491 0xaa45964e338462))) (q (q (w 0x39c618e84509cdf 0x2c6a739c5d50a85 0xbbc6144e75864a 0x67418685229853) (w 0x6741868e3d0afa 0x39de0178aee9c7b 0x239c13b83b51aa5 0x258a6a9c41708aa)) (q (w 0x12244b14e798bba 0x378c2db4e7b8936 0x16762ce84e49cfb 0x15c62c085711179) (w 0x287a739c31d1ce5 0x5d45614e7f8ca6 0x11662be84589d03 0x3a0e120823b03d1))))) (q (q (q (q (w 0x390e21d8e430871 0x30ca742c3cd06a9 0x194c7274c33846e 0x2eca743c6691c9a) (w 0x38d434d83f50802 0x21167268e87108a 0x1b3a5d9c06906b5 0xf6c2c946cf94d2)) (q (w 0x3a26303891c9d0f 0x1fb2745c0df0f99 0x13e2727c1851c9e 0x1a1a746c3c10776) (w 0x2bc2747c6770ade 0x2bc634c86d3078e 0x1a1a6c4c2df1b11 0x17746a64e918af6))) (q (q (w 0x2d9436686cb0bbe 0x3a4e02e85449a9b 0x10e42ce81810ea1 0x19a4665459d882e) (w 0x228c2ac889a9997 0x3a5e2fc85409d2b 0x3a66186819d1631 0x3a6e2268d371879)) (q (w 0x22ca71dce3b0a89 0x101c43f4e9d8cd2 0x5400d875c90ff 0x153c4024e9f803e) (w 0x31c663888229d43 0x3a8e45885531155 0x19ec0f480ab1d2d 0x273e18289ce9d2f)))) (q (q (q (w 0x191c321812d0901 0x32162f68c849d4b 0x3a9e5e881fd0a41 0x39ca754c69b0d81) (w 0xc944894e73834a 0x15846254eab900a 0x3abe2ff8a269d5b 0x3942758c5291c51)) (q (w 0x172435c4e518d3a 0x3ad61cc8b009d67 0x216275bc9050fe9 0x5e427e4eb98746) (w 0x1af472886be9d77 0x2bc47574e51858a 0x3abe14682c695e3 0x38a275cceb90d71))) (q (q (w 0x17646e44ebd8462 0xffc04483aa9b93 0x287275fc5c9060a 0x5e44b84a1d81e2) (w 0x3b06334894e92e3 0x2f0a49cc0f51271 0x19fc5b44bc389ae 0x39a62bb8e6896d3)) (q (w 0x34ba655c6631955 0x1bb46744d2f8dce 0x3b0e376893699d3 0x3912762c17d1bcd) (w 0x1fc4854e458cc2 0x3a463318e909217 0x21fa727c18b1c9d 0x15ac642487f8dda)))))) (q (q (q (q (q (w 0x3ace3348eb2990b 0x2d124ddc2e31375 0x1469a4b4583e2 0x2a7e2a98a9e9a6b) (w 0x2ef217fc2df05fd 0x146c04bbd8cfe 0x368e3528da29b03 0x394271ec07d1c79)) (q (w 0x19cc0814e518cd2 0x270e16f89c28207 0x3672198c2e10661 0x16546e94d9d8b2a) (w 0x37262cb8dc89ba7 0x232a4ebc1a913ad 0xb7c4f248cb85c2 0x43608e810c85bf))) (q (q (w 0x393a4f2cc6d1aa5 0x15446964c6d8cd2 0x354e1598d849a5b 0xb7a465cb631195) (w 0x1bac74742df95fa 0x9fc75b4afd8cc2 0x393e1dd853e9b0b 0x64a747c3f71b05)) (q (w 0xa046c24d679ace 0x3b2673088109d8f 0x20a2765c4c712e5 0x1b02763cec7120a) (w 0xdba5f5c2ef17d6 0xfbc00a4ecd80de 0x24b47634ecf87f6 0x316662c8626925b)))) (q (q (q (w 0x2d9a763c1e1174d 0x1cc0914ed1843e 0x3a2e745882c9da7 0x208476ac0df0f81) (w 0x3b6623d814e9daf 0x24ba76dc6e9197d 0x36e2497c6610cea 0x1354267884d003e)) (q (w 0x3a8675088029b73 0x3642a58beb1289 0x1fec2ae880297d7 0x311662287fa9dbb) (w 0x167424784830661 0x167620b8453009a 0x328c61ec4a91879 0x36475086990dbe))) (q (q (w 0x39cc3664edf925a 0x24544084e739b62 0x16f46dd4edf9dbe 0xd741d083169b77) (w 0x6d44f8862b1dc3 0x7a42f78e470a7e 0x9b46dd864b0d3a 0x147c01f8283033e)) (q (w 0x1a0421785051d5a 0x24b406c87d10a96 0x67e76f85bd0cd2 0x36ea4f8c52d0d99) (w 0x1f0436582c30d12 0x271c4f884b318ea 0x27c606c84170966 0x101c43f8c5912b9))))) (q (q (q (q (w 0x20444f888010dda 0x67c61f828303aa 0x152c3408edf0b7a 0x67e49680d90fa2) (w 0x27c62548e711405 0xc742a281a5154d 0x43c06c854b1452 0x14144088aa78cf6)) (q (w 0x67c6178c41100a 0x67e48a892d01b2 0xedc296859d1041 0x2f42170c2e101b2) (w 0x31662828ead03fa 0x312422883af0b39 0x216c4168d370aba 0x105c22688b711a2))) (q (q (w 0x3a5a2cec8a901b2 0x328a2e3c4b10b8e 0x1a6436f85eb13e2 0x3642a584170b3a) (w 0x31ba42dc92d0a56 0x12a4228831d1762 0x167436f8ca71946 0x193432986450316)) (q (w 0x14ac0cf841710b6 0x3b0c745459d925a 0x216c690894490b7 0x24b40cf80d91592) (w 0x61c3228c6e90b7 0xc745dd8a031762 0x328c33d84a908a2 0x216c34c8ca70bd6)))) (q (q (q (w 0x152c20b859d0dda 0x230a2cec19f01b2 0x208242dc8b70a9e 0x22724f8c81f0a9e) (w 0x24144f8495192a2 0x245449680d90b3a 0x2ec60ea8e9a8b3b 0x1b7c5b381bb1575)) (q (w 0x6ee2de86691d5a 0x16740dd8bb11151 0x25fa0ddc915033e 0x1bb43028c6d0b7a) (w 0x67c0dd86ed108a 0x38475841bb8b3a 0x1a944828a8092ff 0x2aee302859d0a0e))) (q (q (w 0x3124366835305c1 0x105c25989c716c6 0x63471742e181b2 0x10ec14c82ef04d2) (w 0x19a40cf841717d6 0x14b422843538b7a 0x227426386cd0a5b 0x6ec06c841705c2)) (q (w 0x37ec71342e19576 0x36c4ae8299049a 0x141c20b800506a6 0xd4e17086ed0b3a) (w 0x211255dc3c31435 0x205c43f823d1ca2 0x1bb41a988210aae 0x167463681bb05c2)))))))))) (q (q (q (q (q (q (w 0x18140cf892d01b2 0x67a0ddc19f04f6 0x2c3c0f442e184f6 0x1f9a1a9c66d0576) (w 0x219a2cec7e50a9e 0x22aa422c55d0a9e 0x211642288650aae 0x62c3f985eb1525)) (q (w 0x541764a93830e 0x3a8a587c01b003e 0x191435e4bb1959e 0x15643e34bbb8ca6) (w 0x24145624beb8f7e 0x24b40dd80d91893 0x20820cfc19f04f6 0x5fa63ac8270aa6))) (q (q (w 0x31d26ddc1d30536 0x2a9c4164e2f920a 0x67c2828905122a 0x24b40dd80d91c5e) (w 0x154c433419f85c2 0x234c39941bb90da 0x9a40c8883485c3 0x1bac4944825904a)) (q (w 0x3b42138974954f 0x28ac01d84429ca3 0x21444844e71862a 0x22a2428c66b0d32) (w 0xb62745c6ed0dbe 0x55a74bc2d51d7a 0x26b2751c08701fe 0x7a24d6c5050aca)))) (q (q (q (w 0x67451542198432 0x62c6374a2b8a0a 0x38a44124eb18ca6 0xa7415587329d7b) (w 0x3b8e1d083189dbf 0x170c66f86551839 0x3b9e12782649dcb 0x2672774c39312c5)) (q (w 0xc741ab4eeb854a 0x10446ac83189ddb 0x394a777c3a10776 0x394e32586530d12) (w 0xb9a778c55f0c21 0xc3c1c8801b003e 0xbac2244ef3862a 0x6c00a8bb5003e))) (q (q (w 0xe441744bb58722 0xc2c1818427084a 0xdc42228337067e 0xbaa77ac56f06de) (w 0x109c2a28a85030e 0x110c01a835f0cb2 0x19dc2b78ef5088a 0x27e614c89f886bf)) (q (w 0xb1a77ac991003d 0x1c4c0724ef7851e 0x98a072c0050df2 0x1e3a77cc0e50056) (w 0xf240314efb846e 0x1e1277ec3450a92 0xb4a77fc0e901f2 0x266c0104f0199f2))))) (q (q (q (q (w 0x3c1620884f49e07 0x3c1e48289951059 0x3c261d083bf0035 0x1eba785c9051039) (w 0xb9c1be4f0d95c2 0x5400f839105d6 0x343c3c684010036 0x3c3e376895b09fa)) (q (w 0xdf25cdc7351735 0x26544434f118632 0x3c563348eac9e27 0xa645488d0f109d) (w 0x3c6621284409e2f 0x158462c4f1b8cd6 0x10545974c598b7a 0x2406480845304ca))) (q (q (w 0xb2a22bc10f08ad 0x109432f4f1d843e 0x3c7e0c4818b0722 0x1a1a50ac1d71429) (w 0x1a6c7794f218afe 0x308271acc211c6a 0xe942214f238d36 0x1a64335890910b2)) (q (w 0x3c9632a84409213 0x19ac22480d51671 0x38c41e3862c9e4f 0x133c6514e3187ea) (w 0x3cae0ea88109e53 0x19ac3ed8ad51e3d 0x3cb61f8836e9e3f 0x287c2588cf103d1)))) (q (q (q (w 0x15e42de86530d3a 0x112c2e18bb499e3 0x292797c78d0cd6 0x383c1638425051e) (w 0x5e45ef894f10a2 0x2414335882d1e1e 0x3cbe07d8f2e9e63 0x2c84799c425123d)) (q (w 0x160c69f8ce90be6 0xb041a9823d1e5e 0x109408f84449a7f 0x43c4804f3589ba) (w 0x1f3441684a9054e 0x3c3c0bc8ad509e6 0x240613d83f50cd6 0x3c463358c651e21))) (q (q (w 0x242279bccf11c69 0xbac1be4f3981f6 0x247c6728ef69e77 0x19ac4a78425014a) (w 0x23dc48f8eae9def 0x13cc0bc83bf025e 0x1522097c4d51a1e 0x6d62fd81b5068a)) (q (w 0x13f20ddcc690375 0xfbc2794345823e 0x31a61df853e8bf7 0x2574380865319a1) (w 0x1c062ba85bd1842 0xdf2668c6551e21 0x2cc3c7437d8caa 0x3ae465e8cd08167)))))) (q (q (q (q (w 0x192c5534cd18cd6 0x19ac6698cac954f 0x1af428c837c99a7 0xbaa1bec66b0d7e) (w 0xdf45534f3d8722 0x20121bec66b0d7a 0x2a9e40587fb0aaa 0x5347578d7b15e1)) (q (w 0x3cfe335894f10a2 0x34ca733c4d51ccd 0x3d0608788410c7a 0x213a160c2c106a5) (w 0x20021a9c6b90b92 0x125c2764f439c06 0x11227a2c3d9092f 0x9be3358ab504de))) (q (q (w 0x1b2a11fc23f03d1 0x3c9435e44498d12 0x6d400d4ab58cd6 0x125e1ee84969e4b) (w 0x31aa253cd61094d 0x2d8c4684d1f9a3e 0x114c02683309ac3 0x3d4221445388a2)) (q (w 0xffc1f98d829e8f 0x3be677c899c9e93 0xb5416c8b3f1dbd 0x364c76f4b6396c6) (w 0x1ec276fc75305aa 0x15f41b84f4b84f6 0x382a7a6c309010a 0x11c37f41098212)))) (q (q (w 0x165c69688b89c17 0x16542cb87a29e9f 0x1cb41098c028f47 0x3d3c6968a871807) (w 0xd5401483009e9f 0x107c559430186b2 0x107e1928a6b01ca 0x29ae2fe82291465)) (w 0x1ce2559c3f319e9 0xf7e6b2870507be 0x1ce63a98e2905a9 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,1108007568822427798),(5,70126147096801536703266948),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(24,959381083329708165),(27,98967322140813),(30,7342691439533838475398),(41,9187519004480523280552),(44,13825794191),(59,923348437818286213),(71,8892375602350102446216),(72,125908377215123),(74,9335137996365948010692),(82,1148541614736162970),(85,1040433780048076967),(86,508963938873499696),(89,62870636630557474967060496),(103,1013431975708008608),(104,7583793169),(108,6980034645),(114,3099179116718851145732),(129,7859258840735571787910),(132,1787976885251268612),(134,8560194581488607092818),(146,1031448024156020871),(151,77380661308240887092322476),(153,125908377215157),(154,46732801359901),(155,1139543212245655740),(160,6241361941),(161,102265387180181),(162,1153061707440644304),(176,123709957603409),(191,247607957346947703477347958790),(192,15089819494550180372486),(193,218259904036963),(201,1315079681447600132),(202,1315106069726666756),(203,9408979023552627589310),(207,16979255381),(209,810742502202318980),(213,1315079681447600149),(215,1324114368627269638),(218,9076838540037728886919),(219,95668787273862),(220,126455515504774),(221,1080990367828877417),(222,3837377684775725842509),(234,140204713058533),(238,468429893160902701),(241,76473450434678256271859860),(243,441403896880578610),(244,102266259734690),(253,9445818464106941382829),(255,604186074244249544311061151885),(262,1013428127551512736),(264,3355828239),(268,860289795288826018),(279,385041),(287,8892168410377017901201),(292,572025878461669447),(301,102266662445202),(311,5192923327529778956380658074099893),(324,65894021054729772913016965),(330,5704687645),(331,134154713989267),(348,604169449632427742867517317268),(349,1139514621721690274),(351,68725651431484),(352,9445872508948314439842),(354,1139514621251829917),(358,2080959),(359,1035950524204638342),(363,3837377684773242511392),(366,80273342496835),(367,1010193228048634083570570797104),(368,122106193763037307189280812),(370,138554573168781),(371,887298196832829572),(372,896305396087570564),(373,950348591616016516),(374,124804368744580),(377,31435797993689342836023328),(383,30225949719762040749342724),(384,802216581217963559589350285382),(395,954875284611965060),(396,1026932878649892996),(397,1026937276964839556),(400,508963389319012425),(403,139650057355351),(405,468430992672677895),(406,1548317),(407,12027664488512367419431),(408,262474119257666047147497807878),(409,12027736550504854511622),(418,140752589553813),(420,963883583378350214),(421,1035941177416278150),(422,1035945575865442438),(425,5192923331761572799416064630440020),(431,75264635322567262257881236),(442,1044949476249731241),(444,1368114),(445,12839492374438441771036),(446,77380587629359780612186300),(447,15053020595190753755202),(449,923326993851793540),(451,119989023840511190087385094),(452,932334193106534532),(454,572025877991931983),(455,986377388634980484),(456,119860593524899),(458,9445872506199065510045),(459,3837341644433029382212),(468,77078356079854138502127764),(495,1248986026960004440160805377741181053844176940),(501,2271892346101135253292025345753104),(514,72845344589573134576918664),(527,257522661221325985208481259524),(528,14757800630218742456338),(545,14295793812),(548,16845365342),(549,1153060608667197588),(553,2150187986168168849249794175631432),(555,6308945990),(556,9408879935013365555335),(560,122060220711062),(563,1013428127551529110),(574,32988570296337),(575,1153060607123488916),(579,572010485097168925),(587,508960089374457885),(593,2150173130585465956269840052797468),(595,2515281262251981731506388558430236),(597,77380144848953015792959657),(600,1085469776657326242),(602,6510313559),(607,1148557008301703328),(610,8302034724656289218576),(632,794684),(641,92368775725188),(650,572019281391919153),(657,1062977070777794724),(660,1823994134176776196),(662,4095650118955552137298),(670,1076488417469587590),(673,1071984270166769830),(675,563007134804648013),(696,1121524411662205030),(713,2515281263158786803703400460992540),(718,1035953269560516713),(719,68725584339004),(720,68727664844845),(721,123156577378391),(730,13429788193594314358860),(731,13429734148748914294828),(732,13429788193594314162220),(733,13429788191944442740780),(739,2854842513474000280329566383196065650500247714),(743,1080994217999302828),(744,1135039063399170220),(745,77078319244940828349309135),(755,13503521126143398363185),(756,13503584177088541343790),(765,1153045214564835529),(767,1080995317645164718),(768,1144046262788145326),(769,1144045712428351662),(774,1040449725517054102),(786,8389042224),(804,1548385),(811,9445872479811256221844),(843,1148557009039925461),(849,74357940935341590908985522),(863,140754468831420),(865,1148536116574019782),(871,21103604058728380426377553337645482028),(875,1153061708313116862),(876,108313439240333),(892,1751936540138848260),(893,436900846605959197),(894,1769950938648330244),(895,1787965337157812228),(896,77380587629368028023267496),(897,1751958533056086060),(898,1769972931565568044),(899,1842008532686258180),(900,486445941139333188),(903,3350793),(904,1013428127551529120),(906,3252501),(907,3318037),(908,1040457421158785193),(909,3318043),(911,3219749),(912,3252517),(914,3350821),(916,30830043577577798159613956),(917,14352044320389790793794),(918,14499618272979467206722),(919,1783483730447679532),(920,14794766178158820032578),(921,1819512527466643500),(922,1842030525603495980),(923,2271773491464582780496249394085892),(924,262470492037476332792856297504),(927,307041168527758110209454997532),(928,3350845),(929,3837377677628765970468),(931,3252549),(932,277331515718200808123054522372),(934,3252551),(935,3318087),(937,14942340130748496445506),(938,3318109),(939,14610298737421724516418),(940,80273342496875),(941,1026900988382969956),(942,900800198816596040),(943,1040453574143418569),(945,954843394345042004),(946,549710364806472495737670254724),(947,68726724984891),(948,1134987379439861884),(951,1143994578694602878),(952,1080944183911415920),(958,963850593599782998),(961,1035908187637710950),(962,1008886589873487968),(963,810728206269186100),(964,657604719426961424),(966,9445872508950864896200),(969,1153060608667017403),(970,54429382639636),(977,131948576833616),(985,68725987065885),(986,12081062043),(994,508966138500743185),(999,127008023060627),(1001,954875284611965093),(1003,123709018079327),(1005,77078356138425126470566036),(1013,1085494518890438791),(1020,3837377668281373466660),(1028,468430992873914404),(1034,9335011878529454473350),(1042,262473816140686350512724017158),(1048,138548934582325),(1050,2150098844208105591415719610859524),(1052,1117012568181407864),(1054,1085493419378811013),(1055,125908511531209),(1056,712754),(1058,1035953272043544681),(1059,71637415128354257066598598),(1060,1139543211977023648),(1061,77380144857964065217847501),(1062,1148541615004549255),(1063,981901280825409620),(1064,1153061709319676077),(1066,1116972980930379896),(1067,140754468831329),(1068,77380587633871627583520972),(1069,9371981942711529709673),(1070,9445872508401713062036),(1077,8892371098750475092164),(1087,9335137994716411928752),(1096,8560329690577946796126),(1104,554003234286264358),(1111,8389492795),(1117,9408924972109151125670),(1123,508966138500735047),(1125,1837538473264382023),(1127,8892362091551220351172),(1129,69826572435503),(1136,491549),(1137,463922444504809545),(1138,8523849822),(1139,51682885672982),(1140,563009333223923780),(1141,8523595859),(1142,105014636109975),(1143,468430990793293846),(1144,8523849825),(1145,7564052382712138514580),(1146,69827176570983),(1147,1153061708313116883),(1148,8523395679379461947524),(1149,8043501078399339872396),(1150,1007638),(1151,8523595798),(1152,5192923329040788656944703786172503),(1153,434198),(1154,712757),(1155,140204713124076),(1156,77380661434356521475154068),(1157,1085491216597000332),(1158,1148539965200285846),(1159,69827377725500),(1160,5839142982),(1161,5839167558),(1162,8523538517),(1163,1148550411634647238),(1164,8744567407048492089396),(1165,1153060609405649132),(1166,495453140528439366),(1167,14295908533),(1168,2271904730338006202848682145497134),(1169,1148557009912496316),(1170,51682885673030),(1171,1139547611097530583),(1172,1153058410315186389),(1173,12148080760),(1174,983127),(1175,140204713124072),(1176,4464621033075656753200),(1177,64987179143083960426365063),(1178,54432134520902),(1179,1153054010859135133),(1180,86321663098964),(1181,73753182891143743537709225),(1182,74357498236005668642955430),(1183,1040449725517078678),(1184,69827377872990),(1185,1098995421161300169),(1186,47834460618772),(1187,8523849838),(1188,983092),(1189,999917328266346631),(1190,9408852905719019782279),(1191,1148557009576796348),(1192,8486529217774857560160),(1193,10469965852),(1194,81919253839900),(1195,3557064724),(1196,117111747322004),(1197,1153054010859135136),(1198,1153060609002873020),(1199,139104663568468),(1200,139104663273524),(1201,262470492037476332793191841836),(1202,11275567164),(1203,1108003719121911891),(1204,7933005284632488460420),(1205,1108020212937572502),(1206,136903627808916),(1207,117109263868038),(1208,631425893117043759520488333460),(1209,69826572509278),(1210,139102516822164),(1211,1044947826982305928),(1212,77380144857966262831538351),(1213,1153060609002676412),(1214,1144046262788145329),(1215,2150145887743282344719585862893574),(1216,122060220784775),(1217,1013396237888684168),(1218,17047691390),(1219,8523595867),(1220,1139532766213980314),(1221,46733808001044),(1222,1148557008301629628),(1223,16711942240),(1224,1126021967331434643),(1225,16040058974),(1226,1040471),(1227,1040445326731427912),(1228,29140413816852),(1229,3557007380),(1230,4026966036),(1231,68723033743380),(1232,119688268305299409180672066),(1233,1099004217455689861),(1234,1639378441399312433),(1235,69827377725493),(1236,62126433763345),(1237,125908377215124),(1238,1040457422299799716),(1239,508960090515644448),(1240,65893393982526506971332754),(1241,887266306565939270),(1242,794672),(1243,434214),(1244,9445881522749001547998),(1245,32039670540121858879045636),(1246,563012082606874641),(1247,623995533130310267332200071364),(1248,4026966052),(1249,262473514794756239832910438404),(1250,563007134804353069),(1251,572010484829143110),(1252,454914145604223049),(1253,53332488618001),(1254,108308070047826),(1255,76473561146694288360972489),(1256,12683968544),(1257,9335097462319832735908),(1258,76473634987712128721838227),(1259,57181517258799),(1260,1153058409375523029),(1261,8523825249),(1262,3984965149814021595204),(1263,9003074085041039228997),(1264,69827377856604),(1265,76473634987712128990462130),(1266,252566065287064973457032888324),(1267,454914145604149268),(1268,68723033915412),(1269,8389042196),(1270,4169401056556356993053),(1271,8389042208),(1272,8486529193585601749044),(1273,1148555905367113890),(1274,68727664943149),(1275,11878760480),(1276,77380144857964063808266272),(1277,4686036011753440510001),(1278,1842030525804879918),(1279,37783101313563761207640132),(1280,8412616116498780954676),(1281,9408911461862038323398),(1282,563017029335531597),(1283,734156016010969188),(1284,53332488560657),(1285,67623992074260),(1286,4169432588350818664516),(1287,554002134774620228),(1288,563000536661000252),(1289,4169419070955336572998),(1290,1564845),(1291,436895897662758932),(1292,382843355278901268),(1293,1085491218744918185),(1294,846764701413154949),(1295,9335097462319832473769),(1296,8523595827),(1297,436895898602676292),(1298,508967787298521120),(1299,9445881522749001547966),(1300,47834460635158),(1301,8560329707623531487365),(1302,122602056712224),(1303,563000534983155732),(1304,125908376854661),(1305,4868332964281059952613237246247048),(1306,2039860),(1307,936835043887792261),(1308,8892267485169968095374),(1309,4501275802401721557015),(1310,562996686222671901),(1311,1108007568553975958),(1312,563017031214342189),(1313,1135011022027194523),(1314,1368117),(1315,1121527164670107874),(1316,68727664902197),(1317,563017031214735413),(1318,9003056068993060806820),(1319,14430150837),(1320,9003056068993060470893),(1321,1318972),(1322,8523825239),(1323,572025877857533981),(1324,562997787881611284),(1325,9445818464106941358256),(1326,562996688168656916),(1327,5030607103040759198264794079887496),(1328,9076811512392852299974),(1329,1108009218089869510),(1330,572013783833829449),(1331,1144046262788087982),(1332,314470321470415540720478142508),(1333,42374010735752115853511147258352115848),(1334,8523849815),(1335,4685981961960238669894),(1336,1153045213423935648),(1337,9445818456958974943392),(1338,1153054010859167904),(1339,1153045214363574432),(1340,563017031214735420),(1341,9076838540034976899143),(1342,117112082825397),(1343,9445872513900143747260),(1344,6641395388265725198388),(1345,8855473099851636269140),(1346,9076843046387410083975),(1347,463926292795432998),(1348,15053034108739421585474),(1349,4169432575156343152648),(1350,8781690634858913120422),(1351,118211795779765),(1352,9445872500153832145056),(1353,1085495069048594558),(1354,1013430327111630998),(1355,1148541614467629206),(1356,8892371100950437871782),(1357,8560329696077853819015),(1358,1148541614467727510),(1359,4686017992406793510960),(1360,69827377668125),(1361,4464621031974131597329),(1362,544992186539229222),(1363,1080990367829262441),(1364,8892371098750475092104),(1365,562996688168853533),(1366,9076870068535266418886),(1367,9002970490149545255045),(1368,3557031965),(1369,8560329695528098078856),(1370,1153060607123554492),(1371,382851053202341893),(1372,8486403092793753395252),(1373,8892407127547896733865),(1374,9445881522749001416890),(1375,77380661420849020725223623),(1376,8855473082259450224692),(1377,7583563793),(1378,8855464075059792781364),(1379,9372026978707803414633),(1380,9371972920119112179817),(1381,1026930674324349033),(1382,9298240002412830990441),(1383,1080990362527146085),(1384,98966516506685),(1385,1153054010859307215),(1386,140203907621071),(1387,959366237304963204),(1388,77078356133923176916361426),(1389,8412616116501197168692),(1390,9298185943824139755625),(1391,1024029),(1392,434205),(1393,16040059002),(1394,1466390),(1395,7047444454062500708488),(1396,37783101295547713162223652),(1397,4169432588350818648072),(1398,1080994217999302821),(1399,382843355748802580),(1400,633902378470275652120437309614),(1401,8523620443),(1402,123314603042287727034376258),(1403,4169459613798752714829),(1404,1130538760830238870),(1405,53332421550112),(1406,1139547610426384585),(1407,124804368728071),(1408,307042076661112988414421516332),(1409,180243),(1410,87970863448114),(1411,53332421550148),(1412,8523726945),(1413,572010485097603104),(1414,633902378470248625024578281678),(1415,124809201172684),(1416,10134478942),(1417,14966513791),(1418,2251609936497483573855380341899308),(1419,1148536116574019785),(1420,9003051565391419875492),(1421,572019281996062790),(1422,62870636594536924620849285),(1423,8523227183),(1424,1144034165945630846),(1425,1067415241476603984),(1426,508960089911697440),(1427,4685981960860727042128),(1428,4612231016111485501508),(1429,16912310332),(1430,572025879736918076),(1431,134154714497045),(1432,64383048427813251870597268),(1433,8389484636),(1434,68726054076475),(1435,8389361723),(1436,77380587593330981645754388),(1437,69827176046639),(1438,138003609215111),(1439,69825296998447),(1440,307042983687519092713074475052),(1441,37480722203630075017445425),(1442,37480832969660160073408558),(1443,9408979023553701462238),(1444,9408979020803647135934),(1445,8892235975917911220360),(1446,1139534415481462938),(1447,468429892288651341),(1448,468430992672219143),(1449,468430992873742368),(1450,3837386691975651647561),(1451,3837386691975785865248),(1452,4094124070),(1453,1121518367436087446),(1454,77380661380308928101482672),(1455,486445941273698372),(1456,468429892825489444),(1457,1819524074754539549),(1458,8523595835),(1459,1148550411634647206),(1460,1071983720276877513),(1461,9408924972110828986569),(1462,1548320),(1463,1026940575633997924),(1464,4501496501875354517541),(1465,37782953708079925550268453),(1466,4612172464368527114300),(1467,108312969494662),(1468,37782769240639187515318308),(1469,8389091360),(1470,631425591586668718407550746814),(1471,1040449725718405270),(1472,77077913371529712034717864),(1473,14966317181),(1474,968391031027835037),(1475,118207567093831),(1476,68725181653069),(1477,9408947493956987895931),(1478,58830852235332),(1479,8523726907),(1480,1148557009576927420),(1481,1135026966690889852),(1482,65894390187793823386845316),(1483,70126110207819738898407560),(1484,2271899778577775274351287710793772),(1485,277332120402588641210264829996),(1486,12064648055249806393410),(1487,77078097884011393944461478),(1488,981902380337037398),(1489,2576128491365168170659189658861612),(1490,50583642480708),(1491,76473561164678446676459677),(1492,483350),(1493,8560329699926614810760),(1494,8892371093253386739848),(1495,9150670547930928717944),(1496,1080990369707925609),(1497,653663775765798617456075390980),(1498,604183655986723404135114801300),(1499,122408425186410819356295234),(1500,9482765963555997745204),(1501,140754468757692),(1502,70126220933327874010955926),(1503,37783101295547713162223684),(1504,1080983771162443888),(1505,1148538315932745878),(1506,8523620374),(1507,8560226111637156855941),(1508,68727060406304),(1509,70126110207819738898301060),(1510,74357498236005667501834374),(1511,594281344819665938696702656648),(1512,604186074354943536044875022504),(1513,1044949476249747589),(1514,1080995317645164735),(1515,7674750867053080666247),(1516,69827377897575),(1517,1080990362929848399),(1518,7564011834922329342097),(1519,9445881522748665798861),(1520,77078245480485829779865774),(1521,3837359659931050475552),(1522,1842000837849948164),(1523,3154378774),(1524,4612154448320548937801),(1525,8855464061865653248028),(1526,1067478469435760772),(1527,123705862881296),(1528,3837386682078973206596),(1529,18611402971251436539972530031500501053),(1530,68726255427661),(1531,68725651497020),(1532,8560081976655523119113),(1533,6912622639),(1534,56628204453895),(1535,468430992672694351),(1536,896273505820680260),(1537,2555860942180513008015369606545447),(1538,563003285440069692),(1539,53331683303456),(1540,140202431144134),(1541,88255422209552704338296836),(1542,1148554810352263394),(1543,122608969900183),(1544,8560329699926145007752),(1545,53332622876701),(1546,553999385324347465),(1547,9445746397715132653728),(1548,572025879736934494),(1549,905315893877219460),(1550,9335178535360469500129),(1551,122601385640006),(1552,1153060609606951141),(1553,4612194982366663966773),(1554,3837377677628094857224),(1555,4990042279903893563866238705385620),(1556,1044961018638082117),(1557,77380144830940816776732848),(1558,1067410293070250052),(1559,1080989266169765993),(1560,896308694622478468),(1561,508966138500882449),(1562,7785431311700773118084),(1563,69826572509281),(1564,138549740429406),(1565,1260136400224025753728053108804600303204999200),(1566,14965989461),(1567,1035937876733272169),(1568,1080956277666685031),(1569,1080990365681393769),(1570,1080973873006977129),(1571,92369514045574),(1572,8855464075059792781399),(1573,9003074085041173471396),(1574,1108003720128938134),(1575,136905171460325),(1576,307042983687519092713074475045),(1577,134154848739524),(1578,3837377684775725768740),(1579,1099004217455689929),(1580,626471413245770012427306827944),(1581,508966138433806372),(1582,68725651120160),(1583,52232909922324),(1584,1013429776953188487),(1585,1044949476249747625),(1586,134154714497157),(1587,136903493566597),(1588,74357498236005668240351430),(1589,1139548160517644476),(1590,1139536611148849264),(1591,77380587633871624294744226),(1592,810715010317434962),(1593,53332622835729),(1594,8855473082259047522356),(1595,1237045),(1596,1153054010859307209),(1597,117111478526085),(1598,8191322759759008022676),(1599,53332622778385),(1600,846763051541733509),(1601,1153060609606975520),(1602,9076883578784056991945),(1603,563000534513369133),(1604,6510051357),(1605,6509994013),(1606,1139548161054703648),(1607,508967238012313617),(1608,9408884439714182586569),(1609,87970997764105),(1610,138551150149807),(1611,9408924968812025217169),(1612,981897982155915292),(1613,74357424408490929508958408),(1614,9003096605238333579460),(1615,1108007568553951285),(1616,9445746397715132317841),(1617,9445881521099398504670),(1618,1108003719927685270),(1619,1148557009375518910),(1620,9076766473643772338298),(1621,140754200355045),(1622,1139547609218302100),(1623,68723033915428),(1624,761196308023378065),(1625,1148544913002610895),(1626,8388870173),(1627,8389402677),(1628,6510329948),(1629,9187518998432538239112),(1630,1153060607123661005),(1631,1153058410181042407),(1632,1108007568553951367),(1633,8892344050210917433480),(1634,936859236700815493),(1635,1121518367436087431),(1636,9187577559523157352663),(1637,9335137996365948010660),(1638,1108003719927357575),(1639,140752589668509),(1640,77380587588826833404698824),(1641,9445872513349582495892),(1642,9335137999112780685444),(1643,8781695141207319584934),(1644,633902378359595187678180262094),(1645,69827377766487),(1646,81917643235378),(1647,1139527817807634633),(1648,1139528917520589001),(1649,1108007568822427783),(1650,139102516822173),(1651,139102651064477),(1652,9335137996365679403184),(1653,14966317166),(1654,1237042),(1655,1062977070777794597),(1656,633901773933556344464017268898),(1657,11879063581),(1659,125908377288905),(1660,1139548161054703677),(1661,626473226744648405330503794720),(1662,76473782561602588541460497),(1663,4021858626415561875526),(1664,2150158273189152981948456065581074),(1665,563003285574426644),(1666,589329584920792349826102902918),(1667,609136625549358436973267959942),(1668,73753035317191154398240964),(1669,131957302001805),(1670,905316444572663956),(1671,140752589545632),(1672,114905475432480),(1673,122609573044256),(1674,1450016),(1675,1153054010859307153),(1676,139102651064468),(1677,64383048427797858506407997),(1678,123314344747336099095494722),(1679,5132068672287477158941551637012628),(1680,1085491218744680517),(1681,454892702778163205),(1682,9408979023553500029150),(1683,1153060607526084765),(1684,1153060606586691772),(1685,4058752127208774099017),(1686,495452590638293065),(1687,1148550411231879313),(1688,1144032512986611838),(1689,463918595878494230),(1690,1918587496001439842308),(1691,139652338819167),(1692,1080989268317249641),(1693,7010555477762455486575),(1694,901257829432703996034072281156),(1695,348491185451032967698879480624385304576126),(1696,9408852905719624155286),(1697,9445818456959444689056),(1698,508963937866604583),(1699,20605326119329653072614739004164243522),(1700,122060220457095),(1701,122060220211335),(1702,2576145826153012237253678283112484),(1703,1040455223679312073),(1704,8523726870),(1705,68725181423645),(1706,2576128491667288936085707345477676),(1707,4464566973385440542788),(1708,1013429776952729733),(1709,77380587633871627583324333),(1710,53332622811168),(1711,1116979029250982008),(1712,17046528094),(1713,262463237744553761983627837444),(1714,152464114477142015958780081212700852887598),(1715,19949194683203772953444356),(1716,4169459613798484222000),(1717,69826371133527),(1718,1008926177124515936),(1719,77380587593335931865243849),(1720,262470492037476332790507159556),(1721,6912647215),(1722,1067448230181314708),(1723,999917325514866823),(1724,4686022496006420889679),(1725,103915929854108),(1726,55528894382125),(1727,8560329705974398263431),(1728,1918587497101152796676),(1729,119860593524904),(1730,16711483479),(1731,1067476821644779680),(1732,262470492295739760873408970758),(1733,68725987065941),(1734,14295834757),(1735,896324634722041929),(1736,9999654948),(1737,7583686688),(1738,9076870068535266394247),(1739,1044949476249747601),(1740,314474553411819013518708391980),(1741,75264118773201901591314632),(1742,309519165997544756919495245870),(1743,3837386685927331012676),(1744,8707908163813708046500),(1745,76471790025011701868167220),(1746,9003074085041039228965),(1747,9999712309),(1748,1652879341253935148),(1749,393245),(1750,60150036978055297937506438),(1751,117107921592453),(1752,8523595814),(1753,139102651064516),(1754,139102651064453),(1755,62128917299273),(1756,9408852910117267865652),(1757,30225580726324977457053702),(1758,2535563670948496279326199804018734),(1759,3209967671400791711748),(1760,3394583752918373408805),(1761,68726725238869),(1762,1035941177416278183),(1763,90713736257586),(1764,279808000370424893023302664236),(1765,1035947774888738918),(1766,69827377856572),(1767,8523332621290513662121),(1768,12684795957),(1769,279807395833728110513388732462),(1770,3837386691425090527264),(1771,14295400517),(1772,454910297112125460),(1773,9003074083391570214949),(1774,572024229798355023),(1775,68725584339012),(1776,2150098843603384418180325745795078),(1777,1643872141999194156),(1778,770135),(1779,1013431975439237265),(1780,68726725271643),(1781,68726724976693),(1782,14647012043646870560774),(1783,7583793197),(1784,8389533741),(1785,108307734503444),(1786,436895898468458528),(1787,2292174755704676234238832587186220),(1788,2292174755704676234238832788545585),(1789,47834259169287),(1790,1067443828376248418),(1791,32040297616812779986280454),(1792,468426593351049284),(1793,794711),(1794,4026769425),(1795,1085491218744901801),(1796,563017029469773901),(1797,14647012053542475210756),(1798,69826572509243),(1799,981897982156111924),(1800,9003096601389706879145),(1801,1085493417432424617),(1802,1067410293070004260),(1803,69827176570927),(1804,10182836931262867980295),(1805,3837386693624248025165),(1806,59243416400319521383055493),(1807,68726725247029),(1808,67623992074276),(1809,4026900517),(1810,92369446740029),(1811,30225580730828577084424198),(1812,1819512527668027438),(1813,563000534983155748),(1814,37782953708079374922121269),(1815,8855473082259047522391),(1816,633901773564598942792666185888),(1817,572019282331631663),(1818,77380587593330982787858601),(1819,8301940149613669564564),(1820,10773348928149528936452),(1821,628947897750361596845895303334),(1822,76171182104311845520310405),(1823,5111761501465224958596606862622853),(1824,8855247872040303894580),(1825,20605184107795874617124120365495451668),(1826,1139548161390158012),(1827,74357830281905344559308966),(1828,9150598490336890331256),(1829,1139543211976687761),(1830,1139548160853319905),(1831,74357719601440902302277839),(1832,139102516387987),(1833,1130531065322324095),(1834,4686022496006420889647),(1835,563003285440184340),(1836,508963939410526255),(1837,1013408883009814544),(1838,4564059680513210906810829341589556),(1839,50583374045252),(1840,1148554810553598177),(1841,9335128966624020021405),(1842,69218825511269061470003365),(1843,1148557008704381135),(1844,1085493418036633764),(1845,4990069519723467428909853051265186),(1846,563009331076177940),(1847,572025879736918069),(1848,1044961022799683717),(1849,1044962115666559047),(1850,4685981958111746515017),(1851,3136216737647807332357),(1852,21103786620225480697436294949256937516),(1853,2535563671855448907461402672087084),(1854,277331515939669825596911108140),(1855,9335183032362221281449),(1856,7584096273),(1857,837766848812695697),(1858,941309501624598596),(1859,168798831488399070400004514319924462108700),(1860,34156176262752335741722694),(1861,1157564208629399648),(1862,1153045213558136992),(1863,8302016732800721682577),(1864,1153058410315161801),(1865,74357498236005667501695111),(1866,8855464099249048592480),(1867,1819516378978623520),(1868,9003051565391755419781),(1869,139644487000149),(1870,1139547061609234532),(1871,981897982156275784),(1872,1035953269896061033),(1873,7859159740101682143365),(1874,1103503969194827933),(1875,604186074354943536045479067816),(1876,1139544861982810300),(1877,1035920279111114825),(1878,9003096605238333579428),(1879,860291444757594268),(1880,9445872510600669028526),(1881,1153060609606852813),(1882,307042076661112990063823175724),(1883,12080971863),(1884,77380587633871627583520977),(1885,140752589553821),(1886,1000287592003346619396503273478),(1887,9335083938325132976273),(1888,1148557008570163388),(1889,1139543211977023645),(1890,123709957939345),(1891,76473561164685593502040221),(1892,9187577554574884798590),(1893,69826572509271),(1894,1044949476249747591),(1895,1013429776953188485),(1896,9408924972111030116527),(1897,720658413684662405),(1898,8486204891529061244949),(1899,8486313007608073199637),(1900,8228234233164321685644),(1901,1139547611298930919),(1902,1026930677478531177),(1903,279806488733480985624857280541),(1904,954878033323925636),(1905,1026935627428962436),(1906,76473561187224485111636169),(1907,32989308690452),(1908,507587455961990950708201242668),(1909,3557138452),(1910,896273505350877192),(1911,594280135930717298614991380677),(1912,4464621033075992297545),(1913,1031444175731146949),(1914,9224371949235441213587),(1915,9408979012007352770732),(1916,25389656059914327735549958),(1917,92368641335345),(1918,609136323133350497794323972231),(1919,1008923424519667808),(1920,1139548161054703664),(1921,5756041750219114061844),(1922,594279229125618077256545206416),(1923,17047126103),(1924,1076480171736342663),(1925,123157382692951),(1926,11275567157),(1927,1139543211977121952),(1928,9335079439124156481736),(1929,139652204519508),(1930,9335137998565105508516),(1931,633901772974222060490687414333),(1932,134155117174980),(1933,139102919499972),(1934,12819316903),(1935,5172640922157994970015456103596180),(1936,9445854497302812434633),(1937,1153060609002873051),(1938,74357461319995124302078087),(1939,633901773564567410998406316085),(1940,77380661420846272550281435),(1941,1139543212245188734),(1942,8892375592454497812616),(1943,633901773564562907398510543029),(1944,5192923329040788656944154768556119),(1945,14698586293),(1946,76775792561057301798699169),(1947,633901773933556344464419922082),(1948,77380661434356521475154101),(1949,76472417286395292774613124),(1950,65894242622850078675615876),(1951,348491518001465399547181123792765132742805),(1952,6912925769),(1953,15033761879),(1954,436891499951816733),(1955,14295793821),(1956,981899631222128785),(1957,92919201955868),(1958,1031441426616492201),(1959,313080715180081920597080500675855549800514)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506472,get4 s2506472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3be224bc4971dbd 0x2a416d4cf5849a 0x2c8e591851e8153 0x147a77cc55f10e5) (w 0x1f1a7a8c3a30742 0x23627a9c7c10aa6 0x157c3e34ef99df2 0x541754f558f6e)) (q (w 0x230c2ab88729eaf 0x20842ab88169eb3 0x11fc0b289f89eb7 0x3ec78783f50bea) (w 0x3adc7a186ed1e5e 0x3adc7a186ed0582 0x27e678687f48beb 0x3c3670188011d86))) (q (q (w 0x1094766833909b9 0x3ec48f88150fb6 0x3d0c3768c79080e 0x1f4422685f51e1a) (w 0x3ec5b6847e8beb 0x256c3edc6ed02ca 0x1a042fa858d1e1a 0x383a2facf430dda)) (q (w 0x13e477984011e4e 0x1b2c11684a91c62 0xa6416a816505a6 0x1a6c34486ed0d7e) (w 0x19ac2de8c1d0caa 0x3b367a185f51e56 0xb5411681651c61 0x9bc77986ed05a6)))) (q (q (q (w 0xa6432a869b1d9a 0x3d0c37686bf183a 0x9be33585f50b7a 0x204452a84c71829) (w 0x29563358ee48beb 0x200c73a8f391021 0x217260ac7fb1016 0x305475b4ecd81f6)) (q (w 0x3bdc6c14c1584de 0x253c42885c9025e 0x1fec2fa866b0d2e 0x23d22facf43182a) (w 0x20442eb8d2b0c66 0x5f427a48519016 0x1b846228850982b 0x3d0c13785f50ff6))) (q (q (w 0x3cfc27e45f5900a 0x242479c8eb90c9e 0x19ac34c86e115b2 0x2144765881090a3) (w 0x9bc70188011016 0x3544cd87ae84df 0x4cc4d58f470fea 0x9be2fa826f0612)) (q (w 0x17d61b8805506d1 0x2072137c26f1009 0x380c137890504f6 0x2b662278d509213) (w 0x11fc55a80f917d9 0x1bb416a82990d7e 0x115a23fcf0f02ca 0x286c63c831d0952))))) (q (q (q (q (w 0x20b222bc6ed08fe 0x2b644b9447f84f6 0x9ec4138ac11636 0x115c428890508fe) (w 0x2a0222bc90904de 0x265457089011a7e 0x1bb478781790f7e 0x24063f286a50c0a)) (q (w 0x113e319844f0a65 0x175c6a886c90d9a 0x240442888b1116e 0x115e484826f08ae) (w 0x214663c82cf1435 0x286c42883391e69 0x3c3c376866b18f2 0x2a0611a8a9e9203))) (q (q (w 0x31e4480884d10a1 0x2ec442286ed14aa 0x9bc226890908ae 0xfc41fe801488af) (w 0x24060bd8de690a3 0x18146368f371c99 0x3bdc779844295b3 0x19ac4a786e1025e)) (q (w 0x3cea69fc6970b96 0x3e400d8ef30722 0x34fc0978ef701d2 0x1724335894f0dc2) (w 0x2b62097c6970b96 0x113c4b94ad98dda 0x11fa227c5d711ea 0x2424482812f132a)))) (q (q (q (w 0x36ea22bc26f08ae 0x9ec410447f849e 0x34fe11682d29213 0x115c13789051211) (w 0x194432d8bcc84df 0x1504030834888af 0xa7416a46518a7e 0x24267018f0a8cb7)) (q (w 0x2426484827b1e85 0x399c37086c51e61 0x21726ddc26f1212 0x1b846dd8eb9068a) (w 0x24243358f070d32 0xd143ed8f0e868b 0x1b8440847db9212 0x24241a287db1d9a))) (q (q (w 0xa6452984f49b77 0x2ed41388eef0782 0x3c188803f179a 0x196432e864f01f6) (w 0x1a042c8891f084a 0x12a473984508783 0xa6416a816509ea 0x2fb418c86c10742)) (q (w 0x9bc3358dbb0782 0x105432a80fb0886 0x16444848345123e 0x13721e0c6810fb6) (w 0x1bb463c8c851e3e 0x9c23edc4430606 0xaea576c6c115da 0x13d240ac8151e4a)))))) (q (q (q (q (q (w 0x1f4440a4bb582ca 0xf0418187db15da 0x195432e8659084a 0x3ec48f84430c9e) (w 0xd14137866b089a 0x195468f43c19212 0xf0413d83448fb7 0x1f942ae87dc868b)) (q (w 0x1ade35b8ea68783 0x9c2072c0bd01c9 0x3c1a40ac6c10a3a 0xaea097c345025e) (w 0x20543e882e7036a 0x109c21283151de6 0x110c32786550cba 0x141433580fb123e))) (q (q (w 0x2424097826f068a 0x9ec0978908836b 0x3adc495812f836a 0x9be4c38d4c836b) (w 0x644382829b04c5 0x35f40d787290e4e 0x156c17a8bbe868b 0x2056269845e8cbb)) (q (w 0x242619d85730a89 0x1e8e46283e10f45 0x117a495c4910d61 0x29244114aed8846) (w 0x2e3617a8b8c9a3f 0x117a556c5ed1559 0x2f4c1734d4d8c8e 0x379e536881a9b77)))) (q (q (q (w 0x3692739c5a51491 0x169440182630a0a 0x20143458a4914f2 0x1bbc408880b17b2) (w 0xa0440788010dca 0x93441886850d06 0x9fc4fc4683946a 0x36961ce85b693f3)) (q (w 0x24d65ff83b11269 0x150429f8061036d 0x2c363708b0c9d4f 0x32414781470261) (w 0x8040a18040828f 0xd8c17481db040e 0x117c66085cf06ba 0x1af435f86410cd2))) (q (q (w 0x10420a1c0c9028e 0x8061c2838b0f1a 0x8042038cf71d71 0x2d7a100c4250d36) (w 0x802103c2f50aa2 0x640f442018cd6 0x19fc6e2834b0456 0x8ae1c5800908c2)) (q (w 0x3240a181e50261 0x149413682c68287 0x1af475c8d5b051e 0x1904326835d06c2) (w 0x2d340a1846308c2 0x101c34d83850852 0x50e27b817909e6 0x5940a18ac31125))))) (q (q (q (q (w 0x13cc203819f09ee 0x9b40a1879884db 0x50e0cf84f30812 0x4c423080170695) (w 0xd2a136c28f028e 0x190464d428f9982 0x9e2136c26d0d7a 0x187c30d8d05034a)) (q (w 0x4140a38bbb0d7e 0x9b433f80091982 0x10440bc8429169a 0xe2c27984f702fa) (w 0x51e0a183850d36 0x9b606f82a715dd 0x9b440d866d1905 0x21843dd888b05ea))) (q (q (w 0x5f42088e4d028e 0x1a6c1c2838b02f2 0x67c27b816509e6 0xa043ff41438286) (w 0x2582163c895028f 0xcb435e436195c2 0x5f410087b906c2 0x13cc27b869b02f2)) (q (w 0x28405741438286 0xcb63238c6e8403 0xd860c4818b0cbd 0x173e40c819f1035) (w 0x1ff230dc92d1129 0x67c3b1461f825e 0xcd422f492d825e 0x17ee26885fa9907)))) (q (q (q (w 0x1ffa64dc2f516bd 0x13446414d05833e 0x305e2688c169907 0x372c1738b9510d5) (w 0x6c00f80151782 0x341668287fc9783 0x356e5d0819f109d 0x19fc22f86590a91)) (q (w 0x3ade32c845e9b8b 0xd2a692c67d1a49 0x360a765c3bb0036 0xb9c6d94ecd8806) (w 0x213c00d801f0722 0x3282772c4031ab2 0x190448d4ca189a2 0x3bbe26681429237))) (q (q (w 0x20526a6c6411a99 0x192c57c48158cfa 0x246c4b586b895f3 0x1774366496b95f2) (w 0x15546cf4ef7896e 0x17dc1a08a029b3f 0x19f426981969e17 0x1b0434c86f4832f)) (q (w 0x20440b4f0d8d7e 0x1845b34f1f8f22 0x3bcc2204061922e 0x19543448ca89e4b) (w 0x2cdc6de4ca98c96 0xbac22f4dbd9422 0x4f42514f2785d2 0x336c25e84c30516))))))) (q (q (q (q (q (q (w 0x4f606c88e51aaa 0x17542f586c90edd 0x3cae14085029aab 0x12643b18b850041) (w 0xc146174b858922 0x1de42dd4f2f988a 0xf7457b4f318e6a 0x18dc739852287bb)) (q (w 0xaa41348265031a 0x67c097887695ef 0x19646ed82689ce7 0x16944d58c5701aa) (w 0x376e184866f0d5e 0xcec0c3818b0a89 0x383a79ac7e10cfe 0x36ea79bc4d909ae))) (q (q (w 0x19fc3e78369199a 0x4bc2e74dbb8676 0x1bbc65f45cf9036 0x62c0c38a8c9e73) (w 0x4c00e8f2a951b 0x3c5279dc7ef0032 0x742814f158b7a 0xd8279fc0190026)) (q (w 0x164a7aec4230cd6 0x6f46ab8e0109c2 0x1f7c09a82f51392 0x18d413d87871eba) (w 0x355423a86370c66 0x3cfc1e086cd1ca6 0x1fcc5338f150eb6 0x1fa43ec81df030a)))) (q (q (q (w 0x17542a2831d0eba 0x24b43be867f0a82 0x6400e80130fe2 0x13f21e0c1870316) (w 0x5941e687e30dc2 0x8b416c86151ad2 0x61c0c2807f039e 0x742af8c8f0f12)) (q (w 0x4c28180190026 0x17ac3f68019003a 0x19fc2a085d50782 0x61c3f8892d0efa) (w 0x64009875d0316 0x148c3f243c1803a 0x100c7708a130ba2 0x134c0be84f5079a))) (q (q (w 0xc74352818503b2 0x1e242a281df14ce 0x17543f687df191e 0x61c0c5867f0a82) (w 0x299e00c8013003a 0x18441aa8c290fc9 0x1f8c0c283e10cba 0x1fb42a2831d14ce)) (q (w 0x17543ef89471526 0x61c0c5867f0a82 0x251c54987ed0abe 0x62c33f85410baa) (w 0x251c5034a67830e 0x4c3ae855d0abe 0x281e2ea801d0032 0x9d4126891f0fa9))))) (q (q (q (q (w 0x108c2698a3f020a 0x2fe65fc87d0923f 0xf846b48359045a 0x1f8a614c187030a) (w 0x4c3ae8c29123e 0x2a4c3f6801d0032 0x299c50389470ede 0x15142a0831d0baa)) (q (w 0x1d740c581870cfe 0xf0400e80190026 0x6468343c18fce 0x1fca48fc18b030e) (w 0x1f8448f867b132a 0x140a1e0c7e70782 0x4c00e891f8ace 0x29b43f84a078032))) (q (q (w 0x64009801d125a 0x2554339827094cf 0xa6415482af0faa 0x4c3b181850312) (w 0xb52614c019003a 0x114422a8d0782ba 0xc7449687f1057e 0x743b7867b0a92)) (q (w 0x62c3f380130032 0x11b42284455830e 0xe6c1cb441d883a 0x1fb44e28df6872f) (w 0x1f442b3856d0eb6 0x152c00c8013003a 0xc021cdc7e90fb2 0x140a6aac5a70c1e)))) (q (q (q (w 0x35546fbc7710ada 0x30a4169839b0ece 0xe5c3ab874701b2 0x152418e841d0fb2) (w 0x62c3f3876f0cf6 0x24b43f8854b030e 0x1fa4009801d0032 0x24b43f88c2908aa)) (q (w 0x364009801d0032 0x1d7453383ad0a96 0x64009801d0782 0xe6c129813c88ab) (w 0xb5458f81f1073e 0xb4c35784c3097a 0x1fcc345890f0d96 0x11541a485490cf6))) (q (q (w 0x24b406c87f11852 0x1f640c581870fc2 0x6400987e70fd2 0x4f61e0854b003a) (w 0x23c4260839f0945 0xee448786af11c2 0x30a4345894711ca 0x1e1a22ac7e90fb2)) (q (w 0x111452780d51336 0x1fc4673866b0042 0x4c3b1842308aa 0x3d7222ac019003a) (w 0x26743c344c38d32 0x190c22280d501f6 0x108c00c8013003a 0x1f8c2698be09aab)))))) (q (q (q (q (q (w 0x1fc46148d5509e2 0x77c22a876f0986 0x74009876303ca 0x247c3f244558032) (w 0xf846fb491f9426 0x281c3ad82f506aa 0x152c00c8013003a 0x37de13d85029aab)) (q (w 0x13dc27a86230de1 0x12a43f187ad02f2 0x1a9447288f115be 0x1fb2311c6c50d02) (w 0x1bb448fc3cd123e 0x740bc84f709ea 0x394e18e80190026 0x2c7c0f78ee90721))) (q (q (w 0x36ac4708b4d0cb6 0x394c010813102ce 0x7425484c90982 0x1f640f280190026) (w 0x2ada32dc3410fd2 0x59c5b1852901ba 0x1e1c1a2875a81bb 0x116c1b0866d0cd2)) (q (w 0x41c06e87ad1ca6 0x23fc34482130096 0x1b344758a211b62 0x35543f1865b0d96) (w 0x1fa43ec86230fe2 0x19fc5468455063a 0x1d741e0813d0fce 0x37600e80190026)))) (q (q (q (w 0xe421a2c4d31a49 0x1b7c651897b09ae 0x13c44d782990ee2 0x1a641a287e302de) (w 0xd0400c8013003a 0x1b9c48f4361951a 0x134c0bc84f709ea 0xd843f88d8b0fc6)) (q (w 0xc7400c8013003a 0x1bec3f14361951a 0x59c65a87f1068a 0x4c00e83610042) (w 0x1a645f043618032 0x188e33f81e503be 0xb642768b890735 0x5bc25784b9166e))) (q (q (w 0x284c3ad465b8922 0xf3413887ed0ce2 0x13dc27a80f30dce 0xa6415481790faa) (w 0x7465a82d50f5a 0x61400c80130312 0xe4434f8be08313 0x5ac3c484f50806)) (q (w 0x196c3f1818902ca 0xd8425486230fe2 0xd0422a80dd0ede 0x4f433f8a8d063a) (w 0x1d743f381e503be 0xf0400e80190026 0x4f620184f481bb 0x323c56f878917de))))) (q (q (q (q (w 0x302426987ed0722 0x4c00e85eb0bee 0x1f920c4c5d50032 0x18443e885a70ace) (w 0x1fb43f183e106c3 0x251c3b785eb0312 0x152c00c8013003a 0x4146a841898baa)) (q (w 0x1fcc675845588c2 0x3742ea83c10a7a 0x36dc3f146238032 0x13da32dc4a909a6) (w 0x1ce248fc6e102fa 0x36dc700890302ba 0x16a411887e90fb2 0x18443f385670eb6))) (q (q (w 0x1f446b4827b0f0e 0x4c00c854b07c2 0x1d6c17a8b07003a 0x247c3f187d10ace) (w 0x1f7c64787890cb6 0x188c2f584c30fda 0x4c3ae81890fe2 0x14f42ea854b003a)) (q (w 0xf0406e853b0032 0x152c1b041898fce 0x1d9c346839a86c3 0x1d6c2d38a790c26) (w 0xd841ed83d1140e 0x4c00e85eb0fda 0xd862ea854b0032 0x30a41b08a6d0fe5)))) (q (q (q (w 0x1f8449680d90fe2 0xf042a580dd0312 0x64009801d0eba 0x15cc28140dd8fce) (w 0x64009801d0313 0xf341ba87d086c3 0x169c5ba861105de 0x1dc44a38a928737)) (q (w 0x30a44d6875b0736 0xd8479a80d90ec6 0x61400c8013003a 0x8b4312878686c3) (w 0x1f4404281cf04f6 0x64009801d0737 0xd842a58187030a 0x140a1b0c0dd0fce))) (q (q (w 0x24b43be867f1212 0x61c2ea83610fe2 0x64009801d0316 0x2a321b0c0dd0fce) (w 0x299c3f043c18676 0x15021e0c7e70782 0xf043b7867b0312 0x61c3f380dd06c2)) (q (w 0x64009801d0316 0x1f442c1877081bb 0x18dc6ed875b14f2 0x35407d878704ca) (w 0xd8600c8013003a 0x4c00e80191bed 0x1fb46eb8c228783 0x26ac3ad87d10b06)))))))) (q (q (q (q (q (q (q (w 0x30a41b083c10f0e 0x1fc42a580d90ec6 0x64009801d125a 0x61c0c2839a86c3) (w 0x4c00e892d0fe2 0x36821b0c3610032 0x8e21cdc18b030a 0x1cf425182d302e2)) (q (w 0x29a43a984b316f6 0x16cc2f185e11746 0xe6c3ad8d2d1cea 0x1abc20e839f0b4a) (w 0x1fa43ec868b121e 0x3643b18c29064a 0x6449687f10aae 0xd621e0c013003a))) (q (q (w 0x8b431583cd17f2 0x1dc41698187030a 0x30a419285a50b4e 0x155c69685d501b2) (w 0x7400c892d0fe2 0x4243ab44c38026 0x1a3469984510772 0x2d7c35782f90c6a)) (q (w 0x14046968be90986 0x30a419287e90fb2 0x24b43f8855701b2 0x426009801d0032) (w 0x18146958c030a6d 0x18cc346839717fe 0x1abc35983550ba2 0x14942d282ef061e)))) (q (q (q (w 0x4243f2866f0736 0x62c0c281d90782 0x1d8c19287e90fb2 0x1fc42ab80d91852) (w 0x4c00e8019125a 0xc0430582d28213 0x1cac3bf87450bd2 0x114410983b90ea6)) (q (w 0x1a341cb8d2b0a6e 0x1acc31986350d16 0xc943f487d90d5e 0x24b43f8855701b2) (w 0xbe6009801d0032 0x181c3b885790a05 0x13d40b28cb48737 0x138425484a30fc6))) (q (q (w 0x18e43588451083a 0x1fa43ec85330c66 0xd5449a8399079a 0xbe42d2852705de) (w 0x19bc0c581851852 0x155c06c87630fca 0x7400c892d0fe2 0xd541cd83250026)) (q (w 0xbe42d2852705de 0x62c0c287e50cde 0x3643b18c29064a 0x42449687f10aae) (w 0x3cec06e83610eba 0xbe600c8013003a 0x1f8c5348bb516f5 0x107427085b31e9e))))) (q (q (q (q (w 0x14ac3ec86b10d5e 0x2fa469680d91852 0x155c49a83cd0a02 0x7400c892d0fe2) (w 0xe6e25483250026 0x14ac345868d1e9d 0x16cc5d18f4e8783 0x1ac4357839b083a)) (q (w 0x1fa43ec89350782 0x36461483250a56 0x2a1c109850117d2 0x24b43f885571a5a) (w 0xe6e009801d0032 0x63c29487670e65 0x107c4e080d70a1a 0x1e1c41283550052))) (q (q (w 0xd64023858d04f6 0x141c2c386050736 0xc94084852b0d02 0x1f6406c8c290fd2) (w 0xbe46968a870426 0x3741b0875d0aae 0x4c00e892d0fe2 0x1cc206bcf3b0032)) (q (w 0x304210800d0656 0x1fa43ec8b7308de 0x2ffc5f8400d8a02 0x1ac434689630213) (w 0x6445af800d166e 0x26740c780d51bae 0x1f646148be91382 0x153c5fd85010fd2)))) (q (q (q (w 0x640098763049a 0x2cbc781400d803a 0x343f88ce70cd6 0x4c3be87630846) (w 0x3606e8019003a 0x1dc42c18d3f039d 0x375c3e88c23010a 0x30a43b18187030a)) (q (w 0x6400e80130a9e 0xbe6614899d01aa 0x7400c8d190ef9 0x841538da70026) (w 0x1f7417c87f119ce 0x1df43b180dd001a 0x3600c801d0026 0x108c6148b2f1339))) (q (q (w 0x6400e80130ec6 0x339c570802085f3 0x1d8c17c87f10657 0x19bc00c801d0026) (w 0x1df43b1800d0fca 0x3600c8013003a 0x3417ccdf70fa9 0x3600c8013003a)) (q (w 0x7400c801305f1 0xd862e4852685f3 0xe6e26b84d90721 0xf0634c86df14fd) (w 0x10760f281df0595 0x1fc43b886df12f5 0x267414c82a91d02 0x4c78181770f12)))))) (q (q (q (q (q (w 0x99220fc01d0032 0x1f8c0cb81791062 0x1dc220fc24d083e 0x154c2ce87dd1cd2) (w 0x64009801d0aae 0x1b3a210c52b030a 0x1f8c5db88cb15e6 0x25ec36f86ed0fe6)) (q (w 0x128e1c987e90fb2 0x1a4429983b512c5 0x23d42eb89730c66 0x1e22261c7e90fb2) (w 0x4e40a98e810112 0x1dbc20f81970fc6 0x1cd425187ed0986 0xa943f887ad1c52))) (q (q (w 0xa6415482a70536 0xe4c3f481e5133a 0x9342108bfb070a 0x4e600e80190026) (w 0x38a429481ad136d 0x8020a9c7e90fb2 0x1e240bb807f0112 0xe040ef822d046e)) (q (w 0x93409a87ad1e7e 0x3cec06b82f9001a 0xb4c00e80190026 0x36c07081530fda) (w 0x341268bfb0272 0x35c3be82f9083a 0x4c00e8f3b01ba 0x1cec11c42018032)))) (q (q (q (w 0x1bfc20fc16b0473 0x7b44db82d5035a 0x3840a989c10fb2 0x9345fd813901b6) (w 0x343be80dd083a 0x4c79d80d705f2 0x804302801d0032 0x36c070815305a6)) (q (w 0x37420e8bfb0272 0x35c126800d0efa 0x7400c80131e76 0x241c8413985f2) (w 0xa0a0a9c39b0cfa 0x15f414142019a1a 0xf146cb836b0636 0x102404080b70142))) (q (q (w 0x2de0ef80190026 0x9d43e881051961 0x5ac3c4899d01aa 0x4c12682d502ca) (w 0xc6e17c801d0032 0x8dc11580b70f11 0x9d44988105045a 0x1fcc30187ed0bae)) (q (w 0x13d437086ed079a 0x133477782cb0142 0x7940ef81d90722 0x4c06e852b0d02) (w 0x2de0bc801d0032 0x8340efcc7708c1 0x10bc0bc80b709a2 0x24c205bc24d04ba))))) (q (q (q (q (w 0x175c57a8b2505a2 0x276a0f2c7e90fb2 0x167470d822b8c6a 0x1f440f28c6d0eb6) (w 0x14ac3ec8af312c6 0x2fec14d82a50e6a 0xa9c3d680b70fc6 0x37400682a90fe2)) (q (w 0x4e418d87e9049a 0x7479d80d70efa 0x79617c80190026 0x10e41c3c0db070d) (w 0x4140d6890d082a 0x1dbc1cd8903136e 0x1f641d68d1d03ca 0x1f8c5fd87350e5e))) (q (q (w 0x1fc415387ad016e 0x93406e800d0552 0xc6c14d87e9054a 0x3cec06b877d0272) (w 0x64009801d05f2 0x7942f08b088737 0x240c08281530fe6 0xa9c3d680b70fc6)) (q (w 0xbe418d82a90fe2 0x1df409c800d01ba 0x64009801d01ae 0x1bfa006c39b1e76) (w 0xeec1a540138652 0x62c0c28a4c8033 0x2de6c48354803b 0x35e17885ad11d1)))) (q (q (q (w 0x37629a832f0a65 0x10ea09cc1891e69 0x134c51f4153882a 0x62e21a86b28313) (w 0xb4a0f2c3d11375 0xd2217cc68b13f6 0x37dc3c3431b9d1a 0xba423081051206)) (q (w 0x25cc3c1432f801a 0x2c4c232839b8cfe 0xbac174832f0952 0x134c793432f801a) (w 0xcbc3b7867d083b 0x5bc6b6432f801a 0xe0c1c4838f065e 0x3420e432f801a))) (q (q (w 0x2ea44b1441d8cfa 0x4145928afb0972 0x1d644d784a908d2 0x3417582e905ba) (w 0xb6411882350cfa 0xe2420e8d6d065e 0x1086006838f0706 0x20c22f8d1306d5)) (q (w 0xba417384211d3e 0x3a043c4867d05d6 0x10746b6832f0a06 0x341c783830712) (w 0x8415387868843 0x10843b18ce7151e 0x3419782d505ce 0x128e36e89d88843))))))) (q (q (q (q (q (q (w 0x13b43078de915e9 0x1e1c39a8b8509d2 0x8d416a82a9053e 0xb743ac8d9305b2) (w 0x35b4006832f05ce 0xe3c1c18389083a 0xcbe2108769001a 0x1dba06bc49b01ad)) (q (w 0x1194082832f11fe 0x12a400682eb05d2 0xcbc3b784a90736 0x9d408284608737) (w 0x3417488f50c6e 0x1e0c197876f0736 0x341cd8f270cfe 0x14fc1118600865f))) (q (q (w 0x1d3406e42238a8a 0x15644df8b6e8737 0x2dba20ec6050a96 0x10762ac841d0ce2) (w 0x1102210c49109c9 0x12846e444c38cde 0x1acc308818f0d1a 0x169c62d8deb14f2)) (q (w 0xf342b987830566 0x3d1c1b5836d0042 0x21543b48559010a 0x1d6c22086650cd6) (w 0xba417382dd0986 0xe241c78e9f05d6 0x130e281800d0706 0x3642a5808506d9)))) (q (q (q (w 0xcbc5d082e905ce 0xe0c1c4838f1d3e 0x130c3b18503001a 0x130c13e87868987) (w 0x36453e876284fb 0x9f442a892d083a 0x2e8417582e705da 0xe0c1c4838f065e)) (q (w 0x140c2618787001a 0x145c1308b7484fb 0x110a20ec2f51bb2 0xacc53c44c39272) (w 0x19bc07a875b0042 0x24b43b484410886 0x1d8c1758a7d0f0e 0x215413e855f01b2))) (q (q (w 0xe241978ba11e56 0x34173838f0706 0x19bc6e385268a6b 0x1acc2d285a716de) (w 0xb9c17680210566 0x1da42af80d90ec6 0xe241978ba1125a 0x2154006838f0706)) (q (w 0x14d431b827d1e56 0x3643b182e70986 0x3cac42a827d0abe 0xe0c1c4832f1742) (w 0x1e1a261c00d071e 0xbac17384c314fa 0x9f42af80d90ec6 0xcbc5d08f2b10aa))))) (q (q (q (q (w 0x341c783830712 0x36422187628987 0x3cac42a827d0abe 0xe0c1c4832f1742) (w 0x337400682e7071e 0x130c3548a7d0f0e 0x3643b185350c6e 0x2154496855f0ed2)) (q (w 0xcbc5d0827d1e56 0xb9c1c4838305d6 0x330213ec00d071e 0x133466044c389a2) (w 0x1a842e38a028a6b 0x17ac2b686530d3e 0x50a29dc6e71946 0x34244df453d8dc2))) (q (q (w 0x268c176458d86d2 0x19342318cc10226 0x6522cec6590c8a 0x93c131826501c2) (w 0x1e43be45c78536 0x2f413a460380da 0x7c00a8f2a8c1f 0x13f426783fb18c2)) (q (w 0x188e37284f71a1e 0x2172326c49111bd 0x1d0c21b465b99a6 0x1b3e1a08aac8d53) (w 0x29e2398c24d195d 0xf1c22f47398c6e 0x118239dc67f0a7e 0x2f321e3c3c3078e)))) (q (q (q (w 0xd04530473d9d26 0x133463e47438cfe 0x8a430047458846 0x7dc0f882da8ebb) (w 0x53c52181568ecf 0x11f6157847c829f 0x19a478a8e651939 0x1e261e88e868eff)) (q (w 0x1eb621d82ef1671 0x21aa3ecc4cd0011 0x339446f47dd8676 0x1f9615482a70f9a) (w 0x19cc21380ef0889 0x1fa62bf892681df 0xba23f6c6611d39 0x2d723f8c03b018e))) (q (q (w 0x2e2427647f38dce 0x44c232486b8922 0x2e5419a80149197 0x1e1c4ea80aa91d3) (w 0x35fc33f8a1f1212 0x31d433485051d32 0x24262a58ac50fea 0x157c63a875f102d)) (q (w 0x2554222491f8c0a 0x24d61878442925b 0x24e620183f71c1d 0x13cc08d83bb08c1) (w 0xa224d1c4d11a1e 0x3c40914289870a 0x276611480a093ab 0x3c624edc06d0fe9)))))) (q (q (q (q (q (w 0x44c3c349fb8cca 0x2c6c4104a03822a 0x290e04287f4940f 0x1cba526c5850d0d) (w 0x1ba4790439b8736 0x299e25d84ea94c3 0x3bbc5398a751c1d 0xfd42008e0e94ff)) (q (w 0x13f42668938950f 0x2382546c17b09ee 0x2ab63d88a9395a2 0x2ade65f86451819) (w 0x16ac54f81ed18b5 0x2c4e2a68b5e953f 0xcec5034b2f8b4e 0xff46154a07863a))) (q (q (w 0x2d760b582d89673 0x2d72069c25901a5 0xc0c7074b63845a 0x108c3a187dd1a9e) (w 0x2e1441f89f0970b 0x2e563378f24970b 0x2e543ec80c30889 0x1fd46bf8a2b0f0e)) (q (w 0x19fc28287430cde 0x108c5c28f5b15b6 0x11e432f4b858a96 0x111406180c708c6) (w 0x141433f866f0846 0x1b3e33f86ce818f 0x3bcc5d4c5bf1939 0x1e1c06386cf1c1e)))) (q (q (q (w 0x1fd44138d7f1456 0x205c7ad855f0a0a 0x2ed641f866f0a96 0x280a5f0c0851759) (w 0x31cc3c84bf19b1a 0x12a45f083cd0816 0x2b144f887f50ebe 0x2e525dacbb515b6)) (q (w 0x2b1448f8743099a 0x20745c2882718ea 0x96a48fc423176a 0x152432f860103c2) (w 0x33041a384791e6e 0xe1433f8423199a 0xec58c87f483c3 0x7843c38315088e))) (q (q (w 0x14143378423018e 0xd1c50184648077 0x1fd20f0c67f0f0e 0x11e628f825b8ace) (w 0x19bc211803b1e49 0xd0412d873a8077 0xee28284230076 0x3a40638ef3088d)) (q (w 0x28ac3c3866f0846 0x158436785051afe 0x243201dc7f50076 0x338c1a540c79e6e) (w 0x3a4222425b9812 0x19bc4c084478f0e 0x1e4239dc3150846 0x14740e7824716c6))))) (q (q (q (q (w 0x1b040b98b6c8a3b 0x2b6434d87b1103a 0x381256cc66f19ce 0x330c4aa8791055e) (w 0x71431486f30e8a 0x10bc340806d00b6 0x12a423089470baa 0x1d94416882b11ca)) (q (w 0x2394254859d0a42 0x19bc3ea8ad91056 0x280c063882d0612 0x1fd4211830f062a) (w 0x1b428e459d9de6 0x24645c187651a92 0x181428387d50b3a 0x280c063882d0612))) (q (q (w 0x1fd4211830f062a 0x18ac67987b08a3b 0x2394415891919ce 0x12a426883bd103a) (w 0x20b428e83c70e76 0x141c2118a03018e 0xc5618783150c0a 0x209a1e4c3c913b1)) (q (w 0x139228ec8170abe 0x1bce1e6859d8976 0xf3439dc16f09d9 0x16f43bf87f48e8b) (w 0x36023bfcf5b15b6 0x1144473802d009a 0x2766478882a809b 0xd2648b80610691)))) (q (q (q (w 0x2b661f78d4f1c1d 0x1b0a5c2cac1128d 0x2f644164bb591ee 0xefc1dd8bb497c3) (w 0x2fe633c8aec976b 0x9d4534863d1409 0x103a601c68b0d92 0xe141c584df18ae)) (q (w 0x30363378605084a 0x8c439787470601 0x204c59b8dc91262 0x16bc23583cd1046) (w 0x33dc40b85550b5a 0x206421285a7103e 0xe2c2668d9a8603 0x20a44d989fa8e8f))) (q (q (w 0x205c2aa83cd0602 0x10942d3881f19ee 0x30245f043019032 0xc0418e8ab91036) (w 0x10942d3881f19ee 0x206a180c52b1032 0x26ce18e8ab91812 0x367c56882ef1e8d)) (q (w 0x625f0c8190d66 0x206c60480c700be 0x14ac40c842517c2 0xc041e68b27105a) (w 0x17e1c288170aa6 0x5cc1778f470f61 0x14041e684ed1652 0x20725f0cc0d103e))))))))) (q (q (q (q (q (q (q (q (w 0x154c02f8be11cba 0x17e1808819079a 0xd947308b271059 0xd521b2c665079a) (w 0x205c3a3881b1572 0x14ac1e683650e8f 0x207a1b2c9fb05de 0x15542a6881719ee)) (q (w 0xd9621283651573 0x110440f82ef1625 0x19941b2881d181a 0x1094180805f1052) (w 0x2cbc40f405f9032 0x103c220830905de 0x181421283850716 0x169c5af43018cca))) (q (q (w 0xf343a38cf7103e 0x10944fd82ef0a56 0xc0621283011572 0x207c3c885a70f89) (w 0x154c1e68cf70812 0xdfc11a8be486cb 0x2fa41908617005e 0x14042d38c5b16be)) (q (w 0xf344118813103e 0xd9440b855308d6 0x26cc1aa4321884a 0x255415782f9105a) (w 0x205c21283cd088a 0xc8440c82ef0cde 0x20a42a9842506ca 0x110440c852b0602)))) (q (q (q (w 0x20a421283210cde 0x2ca217cc8190602 0xbbc184881f0a02 0x103c24c87b11e8e) (w 0xc0441482f9103a 0xe141c5881900be 0x175c537405f8c0a 0x280c230831d05f3)) (q (w 0xe2c2668b0d105a 0x173c2a9852b0c0a 0x1bd441f8eb88603 0x1a6c1c2838b081e) (w 0xc846da83008643 0xc0641485cf0c0a 0x103c78d835d1811 0x173c1808f37161a))) (q (q (w 0x20ac51a89611052 0xe2c40c852b00be 0x103a02fc605070a 0x3cdc42c875f0dc2) (w 0x20644b085cf0076 0xee34f83850716 0xc0614c8ea315a1 0x7e40508073015d)) (q (w 0x3a8c07f814f192a 0x24b2190c00f010e 0xc847a383190cde 0x103c212813b02f6) (w 0xec1c2838b0822 0x206402f88210c0a 0x181401d882b155a 0x2a4a01dc05f1042))))) (q (q (q (q (w 0x17c41343218276 0x1884360405f9042 0xb5441582990d7a 0x20740b4805f11ca) (w 0x25541818e0f099a 0x19f42228441105a 0x2be425483bd0c82 0x2fc449f846108ca)) (q (w 0x209a02fc423085e 0x17c1b7858312e6 0x314202fc821010a 0xbbc28785130c0e) (w 0x13ac6ae83b30882 0x108c48f87b102d2 0x207c409866b19ce 0x378a1b2c82b0b9e))) (q (q (w 0xef65a085b90bca 0xbec207cdb31031 0x20ac51a88290b9e 0x103c2e7462185de) (w 0xbbc4158a351052 0x28045038dce881f 0x1fd430b83cd081e 0xbbc310896303da)) (q (w 0x17745608dd30a1e 0x204c302826f0bbe 0x18cc3668b651046 0x20ac2e786cb0d22) (w 0x141c4728a351052 0xdd62c1837484df 0x103e41383cd0fea 0x103e207816f09d5)))) (q (q (q (w 0x208453481dd1c45 0x2804207881d0fba 0x1a443198b651026 0x20ac2e786cd0d96) (w 0x141c4728a351052 0x1d1e177826f104e 0x28d44148db30b9d 0x1fd23afc8e51056)) (q (w 0x101c31388598b06 0x144440e8bb90b4a 0x20645008747081e 0x1b2c31982ef0ebe) (w 0x239441586cd0baa 0x103e13788270a0e 0x143c28981f50779 0x2d944118813081e))) (q (q (w 0x1b2c34886330d9a 0x20721dec26f11ca 0xe641cf84e5183a 0x18844b0850f0b4a) (w 0x9bc41383bd037a 0x18cc344882b11d6 0x3932137c8e50d96 0x20ac36583bd8d12)) (q (w 0x14465a88bfc881f 0x188636f8a671059 0x24fa3a3cf371945 0x35bc3a3475f9406) (w 0x152c34c86df0bd6 0x28d441485cf1212 0x1e440b68a66925b 0xdbc40e83cd0816)))))) (q (q (q (q (q (w 0x24242a58a1b010a 0x20b42e7833b0fea 0x28d441489f1125a 0x1b0430c86bc925b) (w 0xfc47918e0e8c33 0x16f42a58b390c62 0x20a42e78909125a 0x5d431049b3946a)) (q (w 0x20741e6840b0f22 0x173c496890910fe 0x18864d98a351052 0x20b443f8b091039) (w 0x18ac2ea89b30dbe 0x242449685bd0c42 0x152c51a88290b9e 0x26ce0ba82d88c43))) (q (q (w 0x173c40e8bb91ddd 0x20724f8ca351052 0x1fd4258869d1c9a 0x173c48487d5125a) (w 0x26cc3108a351052 0x8b43fa82470f22 0x20a42e789090c42 0x26cc40e4621946a)) (q (w 0x12c43c8869d1c9a 0x12c611687d5048e 0x28d4414883f0b9d 0x12c625887f49213) (w 0x21fc496c16f1039 0xecc58449fb8962 0x35742758b3f1aca 0xd3c411881316ca)))) (q (q (q (w 0x20b458582d90c0a 0x21fc40e89fb03aa 0x27ee48488190962 0x3724e1c02d1385) (w 0x12ec4fd4a6f8baa 0x21fc40e81d5105a 0x2da456044b18962 0x15f43fa487f8baa)) (q (w 0x115c74c827c93f7 0x2f0c32f805d0196 0x17dc4e78e0f0852 0x2da428285650a8a) (w 0x12c441386690676 0x28d441485cf0cfa 0x36b423040cb8d32 0x69411281051266))) (q (q (w 0xa1c5ac81e904ea 0x20c4b187b1050a 0x1fd459284830926 0x8d4305881909da) (w 0x1b6c16a82d9107e 0x204c2e485cb1e6e 0x176433e87d51046 0x207467e87910bb6)) (q (w 0x20b434c8669068a 0x17545b4882110fe 0x12c441386210b9e 0x3232112ca351052) (w 0x20b433482250d32 0x20a425885cf10fe 0x23a42304225946a 0x20740b78224850b))))) (q (q (q (q (w 0x175443f882d068a 0x28d441484b10b9e 0x12a475786da844b 0xeac0b986fb0406) (w 0x3afc1ff86c10f62 0x19f433485c9060a 0x242440c86990b9e 0x9d222bca351052)) (q (w 0x41418e85330c76 0x115c79b80c708be 0x1e442e7867d044a 0x209c34c866919fa) (w 0x20a406588210962 0x365a22bc621146a 0x383c47483f313f6 0x19a467e87910faa))) (q (q (w 0x188425888270d32 0x20a42e784570852 0x24ec3fa45d9946a 0x19642ec85c9060a) (w 0x1fd222bc66908ae 0x19a467e87910106 0x188425888270d32 0x17644fd83708bb3)) (q (w 0x10dc17787450bb3 0x14ca2edc9091032 0x105431c845f063a 0x13fc3da865e8c17) (w 0x23a429984290902 0x1a6433487d5063a 0x19f406588211e6e 0x20a42e78621044a)))) (q (q (q (w 0x14647864745946a 0x17f42ec8d97058a 0x1d146048e0f07e6 0x182c2ed84930f62) (w 0x19f411287d51e6e 0x1e4426f88190b9e 0x242434c866919fa 0x32c41084b1104e)) (q (w 0x115c3108a351052 0x17fc6bd86c087e7 0xfcc1c085c91d7e 0x19a467e879108ae) (w 0x32c25888270d32 0x2b0c72d43f38c42 0x2f5460b845782ca 0x20741a281970dc2))) (q (q (w 0x12c441385cf07e6 0x32e51a88290196 0x20821f9c06f06d5 0x115418e833b05f2) (w 0x32c41686cd0952 0x173c2588827044a 0x32e3108a351052 0x28d441484550b9d)) (q (w 0x207c2e78a070952 0x1b3451a88290196 0x150c2b987f4844b 0x17546d88455834a) (w 0x173c1128ac10676 0x12c651a88290c0a 0x894560833b08c1 0x28d441486050b9e))))))) (q (q (q (q (q (q (w 0x9e2258c4b10952 0x1754258810508aa 0x18141128ac10676 0x89651a88290b9e) (w 0x1ec43c886e11519 0x5bc0b3816b103a 0x115651a88290b9e 0x15cc0e78b7706d9)) (q (w 0x115416c822d0fea 0x45403d8279034a 0x173c19d87cf1406 0x8944168a351052) (w 0x9546b144b1820a 0x9e413a81ad04a6 0x115416c82350462 0x208c4098a030046))) (q (q (w 0x414112882d0b9e 0x28d441484b11042 0x108c67080c68963 0x146651a88290b9e) (w 0x30d22ecc4d31619 0x8dc67d45db80f6 0x124c512460b87ce 0x182c3c88dad0f62)) (q (w 0xcf42ed8821123a 0x191c215831d0676 0x18843ea846308c2 0x1a6433e80cb103e) (w 0x12c428c88190b9e 0x28d44148225105a 0xe945b68f0c8c17 0x3cdc26f860506d6)))) (q (q (q (w 0x116c3238225105a 0x173c21585db0c16 0x116e3ea8a351052 0x1e44786823713a1) (w 0x191c22d83ff0746 0x182c79b84df0c0a 0x20b451a88290b9e 0x3c7c6d6445b844a)) (q (w 0x1bec1f387b10f22 0x116c232833d09d6 0xd3c3ea860b0952 0x12c428c88190cfa) (w 0x20a42e78225105a 0x89c196445b946a 0xd140cb86e1153a 0x173c3ea845b103a))) (q (q (w 0x20b434c8a351052 0x20b422a84b1044a 0x19f45a34225844a 0x20745dc8c78865b) (w 0x9ba22ac225104e 0x12a4065881f0c42 0x170c5b686be88b7 0x247228cc1650963)) (q (w 0x18842c18d6f0baa 0x208418e80cb103e 0x28d441485cf0676 0x1b7c3fa8225104e) (w 0x3cdc1128827105a 0x20a42e7845b105a 0x359416b445b946a 0x35742758af314d2))))) (q (q (q (q (w 0xcb441684bb16ca 0x2d5c29b85d50426 0xd3c4118813123a 0xc7411288270c42) (w 0x207c19d88210a02 0x116c22a816d0196 0x1e4451a88290b9e 0x18ac6fe81ce85af)) (q (w 0x1fd42c182470106 0x247429b85d5034a 0x2084280831d0c42 0x28d441485cf0676) (w 0xb5c20580cb103e 0x29fa041c225104e 0x8944138bb90a32 0x28d441485cf103a))) (q (q (w 0xb5c2fd8e0e85af 0x20741128bb913e2 0xb5e51a88290b9e 0x20c3ea8d4d18dd) (w 0x173c1968b49044e 0x89441386df0d32 0x20e51a8829105a 0x87437d83950f61)) (q (w 0x1b7c3ea86311ade 0x89441385c307fa 0xb5c2e78ce11032 0x5bc42c8a351052) (w 0x20b404184a91e6e 0x209c51a88290b9e 0x10ea041c2d7044a 0x12ec137421d9a7a)))) (q (q (q (w 0x32c40f8621044b 0x283c36540cb85ae 0x17e02f87f484df 0xcb2041c0cb0105) (w 0x3142065c5f109b2 0xb5e62a8c9b1c36 0x1b3a1cac2f11445 0xedc366440b8ac2)) (q (w 0x2d0425b83cf06aa 0x20c40b86051026 0x1246b344558d4a 0x10fc1ad83550056) (w 0x6f42478b4f0836 0x315428781f508aa 0x205c2ae8b071026 0x6f651a88290106))) (q (q (w 0xd5422ac4e10d95 0x1d3407180070666 0x116e39587570e26 0xf3c36383b706a9) (w 0xccc1ab4537896e 0x116c3a68001004a 0x376424985370eae 0x18e428083951392)) (q (w 0x280458381bd0c66 0x173c22688231026 0x20c40b881f0aba 0x121a0deca351052) (w 0x144c0fa8b4102d2 0x20842808b5f0212 0xbbc18c81e10726 0x110463280e912aa)))))) (q (q (q (q (q (w 0x20644b08423088a 0x205c2ae8813037a 0x18142e7881f0106 0x116e3528a351052) (w 0x3bbc53f85191c1d 0x173c22d881d1772 0x116e3028a351052 0x14f428cca8709e5)) (q (w 0x28d441485cf09a6 0x170c42b45f18dbe 0x17c440e86df0bf7 0x96a305c45b105a) (w 0x182c70787471e6e 0x20a42e7867d0106 0x20b436f8699146a 0x124199445b88b6))) (q (q (w 0x1392305c35506b6 0x188625b84e5879e 0x35fa03ac0751639 0x3402367c5050ace) (w 0x258a060c4730182 0x2a7c72c83dd171e 0x18321eec5d70a02 0x17c4164473868e)) (q (w 0x1194230867d0952 0x3c19e875f022a 0x2aba02fc8170846 0x1904223860d81f2) (w 0x2ab2223c42308c6 0x36d401a882b1e8e 0x111e22387139406 0x20aa3a2c0f91b5d)))) (q (q (q (w 0x1e1c074897511ca 0x108c22384a90e8a 0x1c4c54e444793b6 0x111e2118447105a) (w 0x1c4e50180790fe9 0x11923a2ca43102d 0x110c32082ef1dda 0x108c3c380e9088a)) (q (w 0x1d1e3a2891f00ca 0x352c3c884a918fd 0x118a035c74500d6 0x19041f1816d145a) (w 0x1d1c039860d0f22 0x1ae211874500d6 0x1ae03584471039 0x1543c380e912d9))) (q (q (w 0x199433c860d08ca 0x1c4c211806b1052 0xa646408ad080d7 0x390440f416d89e2) (w 0xc04518890b0d5e 0x20740be8283010e 0x2ab434080f902da 0x57c23b812682db)) (q (w 0x1c6c294809302c6 0x8bc16a82ad0e66 0x4ec0b6879102d6 0x18dc1298255155a) (w 0x8c411881304ea 0x24e0828a031292 0x24c415866b18c9 0x17a049ca030846))))) (q (q (q (q (w 0x3a41978169135e 0x207421780f912aa 0x108c48684a9153a 0x375c5af405f8126) (w 0x1114335882b0b4e 0x17e211891f00be 0x1ab40fb8b370e09 0x1cb434684850d62)) (q (w 0x208c40985e90ef6 0xe4c091816516ae 0x49c3d98954824f 0x17c413845b1056) (w 0x140448e8aa50426 0x1b14063891f00d6 0x2a7440e8ca5085e 0x119418e890d0952))) (q (q (w 0x141c21180930cfa 0x20ac22d882680bf 0x13a4275849907c2 0x1e446d687b102d2) (w 0xcec1a3881718fe 0x1f54283805f1042 0x19f4652846500d6 0x24342548a9d103a)) (q (w 0x207a02fc0930846 0x19f4652805f172a 0x24c211890d09ae 0x1fd42bc831480bf) (w 0x1b3421183650882 0x19ac36586910c66 0x17c41688e51056 0x103c5f68c1c818f)))) (q (q (q (w 0x31c40e8db51b66 0x20ac34480830cd6 0x17c41688e50d96 0x260a093c4a9018f) (w 0x2ee435e415f81ea 0x2ab4470882b0532 0x12ec40e815f0f62 0x118c320864b018e)) (q (w 0x24c0358423024e 0x31e302805f105a 0x24c035815f1559 0x49e478881c80d7) (w 0x1ae02f882d00d6 0x25ca0b1c67f08c5 0x20840b4c2f9170e 0x36d44ba80e903c2))) (q (q (w 0x31c413806b1056 0x24c211805f105a 0xba202fc949123e 0x2fe46638b5b0186) (w 0x24e25d8cb880d7 0x1202063c1f30a2d 0x383a01ec441007a 0xb620b6c4cd09a2)) (q (w 0xf746a341e183de 0x2b041f08bd91dee 0x20844118813104e 0x1a7c66c41f395e6) (w 0xc0636f8bde85f3 0x1b5463782271371 0x1ac4b642278d32 0x13d2035c42318ce)))))))) (q (q (q (q (q (w 0xf3c603431582f6 0x19ac36f8226865f 0x44078828886cb 0x159c50f43dd82f2) (w 0xe9c18b44478a0a 0x1c246ec44778072 0x18de17a85a70c1b 0x86236ac281101d)) (q (w 0x2e7a0fcc28d03f2 0xeaa10cc6450c82 0x12f447241ff83fe 0x10b621686a2897b) (w 0x1dc2351c2af0f71 0x10a44f1470984fa 0x5418983608e27 0x1021b0c6710342))) (q (q (w 0x4bc3ff404181fa 0x3ac07e87088e37 0x3f60b5879a81d7 0x206c44b8a3d0f75) (w 0x3114406474590ea 0x1ffc06c87fc8e8f 0x1dc601b83aa8ebf 0x23947198de912c5)) (q (w 0x216617a89dc90af 0x18241dc846d1241 0xb4c36586c9041e 0x29241cf86a51656) (w 0x23c6154890f0d16 0x242607480f90711 0xb9c384856b06d9 0xff41b8490b85d2)))) (q (q (q (w 0x325a499c303123f 0x6224a4c4d302f6 0x1b8411341898cfa 0x10ac3c349558cd2) (w 0x19a42e48f0092c3 0x207c6e9826e9307 0x258c11a89831402 0x177c2ee86890d22)) (q (w 0x2d941c986cd0d96 0x204c41184a902da 0x36a20b6c05f1032 0x1aba137c5e7163e) (w 0x179e15682d303e2 0xe5c4f0839919fd 0x186e330861a8733 0x28aa357c6611db5))) (q (q (w 0x1b8c55b49838ace 0x14f6267853c93a3 0x28720c2c1850fe1 0x19a44e747f182ee) (w 0x276e3228eb0939f 0x14d21bec6eb06f9 0x1bac32d45358852 0x232e21588ca93c7)) (q (w 0x29824f8c6651499 0x13645da49fb8cc2 0x283e0068cf0940f 0xd7a50ec66918b1) (w 0x198c380435f8cca 0x287e2ae8c248e03 0x3cc2511c3f71dc9 0x441444a258b2a))))) (q (q (q (q (w 0xa261fd8ad88023 0x38c2515c5971735 0x1ad435b4a2d8dda 0xe461c88bc08d6b) (w 0x1aa20c3c1871b75 0x329461346a985ea 0x125e0b984968d6f 0x2e4058821b0141)) (q (w 0x21c42ab88c08437 0x23042a788b4947b 0x293620387f29487 0x1cca530c5531181) (w 0x31c2546c7531c2e 0x2bda2ccc59b0b32 0x1c70c4aa59be6 0x12244d083310e2a))) (q (q (w 0xbbc21b849b093e 0x239c18e83b50b1a 0x152c20b819f1452 0xcc6002834f01b2) (w 0xcc217fc39d05fd 0x203c6208807021e 0x1fd42828671033e 0xcc606c8c43185e)) (q (w 0x33c18e84a91249 0x1ebc4df858d02f2 0xcc44a28a5d05de 0x152c20b87f50ce2) (w 0x310c282819f101e 0x2a92198c0d9185e 0x33ba2c6c0d90a96 0x10d470f8e2b0b4a)))) (q (q (w 0x55a492c2a905de 0xde01b814f03fa 0x7f61728d75029d 0x48a172c6d9029d) (w 0xd761b3835d0e7a 0x2134267801f0e11 0x13f427a86f11922 0x3cbc186864106ba)) (q (w 0xdc0fe85230a42 0x1ebc0bc858d01aa 0x1414198825d1556 0x105c6178c43101e) (w 0x1a040cf80d90a96 0x28542ff86da8663 0x190c77a870908b2 0x1aec1d70c82)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(4,1108007568822427798),(5,70126147096801536703266948),(6,163),(8,923325895078477957),(9,119989687954832939647385604),(10,119860593524869),(12,1035942826683719814),(13,119860593524871),(14,1099005867796832419),(15,119860593524883),(16,702641815212294172),(24,959381083329708165),(27,76168968220283631291310228),(29,5172556729842136537875274057547828),(30,41543324325933486026418997499897487494),(32,59244043621148172366184581),(38,232759024658543935502294417429),(41,9187519004480523280552),(44,13825794191),(47,118211795648564),(48,1148550411634647175),(53,1121518367436087458),(58,62870636635070971340005509),(59,923348437818286213),(65,139101711269940),(71,8892375602350102446216),(72,125908377215123),(73,8523620444),(74,9335137996365948010692),(82,1148541614736162970),(84,364824557313466377),(85,1040433780048076967),(86,508963938873499696),(89,62870636630557474967060496),(91,17614380537603814786565167115988516870),(96,2150170652589545835751205056823317),(99,3984965149812410785837),(101,1148557009375387855),(103,1013431975708008608),(104,7583793169),(105,7748474768760792842387),(107,563012081533165641),(108,6980034645),(110,807170154911494033511581073480),(114,3099179117818564100100),(117,1080963426908545158),(119,14295670931),(126,123154966773793),(129,7859258840735571787910),(132,3837386691974577856580),(134,8560194581488607092818),(146,1031448024156020871),(147,1008905281101340724),(151,139102516093015),(153,125908377215157),(154,46732801359901),(155,1139543212245655740),(156,69822882408029478682918998),(158,1013431975707672721),(160,6241361941),(161,1153060607929073883),(162,1153061707440644304),(163,16711860310),(167,76168968238295280820322444),(169,116004181540884),(175,1013427024684040328),(176,123709957603409),(177,1040453574143393942),(180,7932775561465785286759),(182,42041399461045030770020522579374964788),(191,247607957346947703477347958790),(192,15089819494550180372486),(193,218259904036963),(194,896314743211597958),(195,70126220901799928511668391),(196,1148541614467752086),(197,4612172453921019101205),(201,1315079681447600132),(202,1315106069726666756),(203,1148557008301646014),(207,16979255381),(209,810742502202318980),(213,1315079681447600149),(215,1324114368627269638),(218,139102516478039),(219,95668787273862),(220,126455515504774),(221,1080990367828877417),(222,626470506071560215876713750580),(234,140204713058533),(238,468429893160902701),(239,122060220710965),(240,4094009376),(241,76473450434678256271859860),(242,2292174754193703449684779915591684),(243,441403896880578610),(244,102266259734690),(249,39881505273453118073401876646560604212),(252,105016045478050),(253,9445818464106941382829),(254,76171182140329097063276692),(255,4949492320208892321053154259402920),(256,9150490383051824218260),(259,486445391383535689),(262,1013428127551512736),(264,3355828239),(268,9408942992007232037030),(269,62871743399174749788635270),(270,7383104138712711135512219638857748),(273,628947897750361596845895565510),(274,6641399880869498069044),(275,77380661434359821083852962),(277,8523620435),(279,385041),(284,14610325736477352624144),(287,8892168410377017901201),(292,572025878461669447),(301,631423777459952433327421112520),(310,46733808017437),(311,2576143351784164732482511178178604),(318,80273342496881),(322,67103426737414140121596054),(324,69823768085966836477624372),(327,609136020754357694537387278535),(330,5704687645),(331,134154713989267),(348,604169449632427742867517317268),(349,1139514621721690274),(351,68725651431484),(352,9445872508948314439842),(354,1139514621251829917),(355,14362280022),(358,2080959),(359,1035950524204638342),(363,1382798666091332498693438533555644461717463106),(366,80273342496835),(367,1010193228048634083570570797104),(368,122106193763037307189280812),(370,623981326038050252678826721424),(371,887298196832829572),(372,896305396087570564),(373,950348591616016516),(374,124804368744580),(377,31435797993689342836023328),(380,633902378211994207992644591822),(383,32946918257610494450909188),(384,1148557009375371469),(394,1013431975908974737),(395,954875284611965060),(396,1026932878649892996),(397,77379554454049721255460998),(400,12080619549),(403,139650057355351),(405,76472491149923984379772981),(406,9408979020804720935127),(407,53331616145440),(408,72543851117026811979685973),(409,12027736550504854511622),(418,1148557009174143191),(420,77077913371533560258347208),(421,1035941177416278150),(422,1035945575865442438),(425,5192923331761572799416064630440020),(430,2843678529413722065294355256115141129220104324),(431,9187518997333227937940),(432,76473007717344430653874309),(434,77078356160951921304838306),(442,1085481872896065705),(444,1368114),(445,12839492374438441771036),(446,9335174023513430991036),(447,15053020595190753755202),(449,923326993851793540),(451,14647097636781151133702),(452,932334193106534532),(454,572025877991931983),(455,986377388634980484),(456,557138912068617926376648736870),(458,436895898602676297),(459,468425493705203782),(460,4686036001855420047430),(461,149741855825782718108923087000120150310956),(468,77078356079854138502127764),(478,1139543212245655675),(480,1148557009375502524),(483,131406069620886),(484,16040190086),(494,123708816728197),(495,1248986026960004440160805377741181053844176940),(501,2271892346101135253292025345753104),(505,936859236700815495),(514,72845344589573134576918664),(517,1085494519158989007),(519,596756318240571780951165354036),(526,309517654655852341341196984373),(527,14610325736477352624161),(528,563003286044188752),(534,74357940935341589365407891),(545,14295793812),(547,1139537714687090857),(548,16845365342),(549,1153060608667197588),(551,4685981958661636546583),(553,2150187986168168849249794175631432),(554,572024229395669073),(555,1013408883010314292),(557,9335137994165380874292),(560,122060220711062),(563,1013428127551529110),(569,1040449725516660871),(571,116561655931021),(572,604186074318050047898529726516),(574,68722698199057),(575,3689646084756466712582),(579,572010485097168925),(587,34156065550755547723612189),(593,9408979025202364735701),(595,2515281262251981731506388558430236),(597,77380144848953015792959657),(600,1153060609002676256),(602,6510313559),(606,69827377717335),(607,1148557008301703328),(609,9076811512392852299911),(610,8302034724656289218576),(626,436900847076106313),(632,794684),(641,92368775725188),(648,468430992672440327),(650,572019281391919153),(652,77380144799411771765325876),(654,8855337974270226407476),(657,1062977070777794724),(660,1823994134176776196),(662,4095650118955552137298),(666,1108009218089869447),(667,38387896246746154290192452),(669,77077913371531361771659426),(670,140204712927451),(673,1071984270166769830),(675,563007134804648013),(696,1121524411662205030),(710,8449171783546856448020),(713,2515281263158786803703400460992540),(716,12080472146),(718,69825498677328),(719,68725584339004),(720,68727664844845),(721,123156577378391),(730,13429788193594314358860),(731,13429734148748914294828),(732,13429788193594314162220),(733,13429788191944442740780),(739,10773348945742319231020),(743,1139528365549494324),(744,1135039063399170220),(745,77078319244940828349309135),(748,77078356133924276428005582),(749,950370033166598281),(755,8389607469),(756,13503584177088541343790),(760,9408979020803848175668),(762,1044949476249731207),(765,1153060609002676321),(768,1144046262788145326),(769,963863238788849750),(773,807168341448901064183173947460),(774,32644834507272615811907604),(775,3355615251),(780,9335178535360469524668),(781,139104664338552),(783,1139503072822354004),(784,572010485164662857),(785,1148554809278275744),(786,8389042224),(795,37783101295547712356818964),(804,1548385),(806,9372080965826292457557),(808,609138438975003871660595593416),(811,9445872479811256221844),(813,9445872513350320693396),(814,4612194980717128228937),(833,1157563659410702432),(843,1148557009039925461),(849,954848891298807869),(852,3837377681477190885412),(855,139104932995303),(858,636377653311096785366848798888),(859,609136020496080754006671147156),(863,140754468831420),(865,1148536116574019782),(871,1040457422433755271),(874,16913473660),(875,1153061708313116862),(889,114907488723036),(892,1751936540138848260),(893,436900846605959197),(894,1769950938648330244),(895,1787965337157812228),(896,9445872513350387933352),(897,1751958533056086060),(898,1769972931565568044),(899,1842008532686258180),(900,131951194325124),(903,3350793),(904,1013428127551529120),(905,76473634987712128990503090),(906,3252501),(907,3318037),(908,1040457421158785193),(909,1139528367764471929),(911,3219749),(912,3252517),(914,3350821),(916,30830043577577798159613956),(917,14352044320389790793794),(918,14499618272979467206722),(919,1783483730447679532),(920,8389042212),(921,1819512527466643500),(922,1842030525603495980),(923,2271773491464582780496249394085892),(924,563012082606768179),(925,6510313552),(926,74357498236005667501834391),(927,307041168527758110209454997532),(928,3350845),(929,1040455223410835663),(930,76170222797047273213313074),(931,1117024662406365289),(932,277331515718200808123054522372),(934,3252551),(935,3318087),(937,14942340130748496445506),(938,3318109),(939,14610298737421724516418),(940,80273342496875),(941,1026900988382969956),(942,1144046262788145295),(943,117661972627560),(945,954843394345042004),(946,549710364806472495737670254724),(947,7315234848),(948,1134987379439861884),(951,1143994578694602878),(952,71334298126143472312582309),(958,963850593599782998),(959,5132046380903403782527465351356468),(961,1035908187637710950),(962,1008886589873487968),(963,810728206269186100),(964,20605326109423714648438051064108302364),(966,9445872508950864896200),(969,1153060608667017403),(970,54429382639636),(977,1080922741421121609),(982,633901773564567340621071032340),(985,68725987065885),(986,12081062043),(994,508966138500743185),(999,127008023060627),(1001,954875284611965093),(1003,123709018079327),(1004,1108009218089869462),(1005,5132043909859360581162755589120148),(1006,8892371098751414640836),(1010,9371905371622259269685),(1012,1139547611097391305),(1013,1085494518890438791),(1014,139104663568484),(1016,103364630290565),(1017,77077913376038260135559344),(1020,3837377668281373466660),(1028,468430992873914404),(1034,1148541614467727558),(1042,262473816140686350512724017158),(1048,138548934582325),(1050,2150098844208105591415719610859524),(1052,1117012568181407864),(1054,1085493419378811013),(1055,125908511531209),(1056,712754),(1058,1035953272043544681),(1059,71637415128354257066598598),(1060,1139543211977023648),(1061,77380144857964065217847501),(1062,1148541615004549255),(1063,981901280825409620),(1064,1085487370991116421),(1066,1116972980930379896),(1067,172884213875450591051404316483634260820012),(1068,3984965149814021595209),(1069,9371981942711529709673),(1070,9445872508401713062036),(1077,563003285440143392),(1087,594280437793160743656610455604),(1096,8560329690577946796126),(1104,554003234286264358),(1111,8389492795),(1117,9408924972109151125670),(1123,508966138500735047),(1125,135254360244371),(1127,8892362091551220351172),(1129,69826572435503),(1136,491549),(1137,463922444504809545),(1138,8523849822),(1139,51682885672982),(1140,8043748802220925706402),(1141,8523595859),(1142,105014636109975),(1143,468430990793293846),(1144,572025878998433845),(1145,7564052382712138514580),(1146,69827176570983),(1147,1153061708313116883),(1148,8523395679379461947524),(1149,8043501078399339872396),(1150,1007638),(1151,8523595798),(1152,1013431975439212689),(1153,434198),(1154,712757),(1155,140204713124076),(1156,959380530956247174),(1157,69822882403525879189782660),(1158,1148539965200285846),(1159,69827377725500),(1160,5839142982),(1161,5839167558),(1162,8523538517),(1163,1148550411634647238),(1164,8744567407048492089396),(1165,140754468921580),(1166,495453140528439366),(1167,8892375591354986168456),(1168,2271904730338006202848682145497134),(1169,1148557009912496316),(1170,70126146709430938404036629),(1171,1139547611097530583),(1172,1153058410315186389),(1173,563017030140862524),(1174,123157382332449),(1175,140204713124072),(1176,4464621033075656753200),(1177,8892375595753301155976),(1178,125908377247892),(1179,1153054010859135133),(1180,8302016732799110881332),(1181,73753182891143743537709225),(1182,74357498236005668642955430),(1183,1040449725517078678),(1184,69827377872990),(1185,1098995421161300169),(1186,47834460618772),(1187,8523849838),(1188,9408924968811555430545),(1189,999917328266346631),(1190,9408852905719019782279),(1191,1148557009576796348),(1192,8486529217774857560160),(1193,10469965852),(1194,77078356160945324436471970),(1195,3557064724),(1196,117111747322004),(1197,1153054010859135136),(1198,1153060609002873020),(1199,139104663568468),(1200,7933050310181522538548),(1201,262470492037476332793191841836),(1202,11275567164),(1203,1108003719121911891),(1204,7933005284632488460420),(1205,9445872506201817268374),(1206,136903627808916),(1207,117109263868038),(1208,631425893117043759520488333460),(1209,69826572509278),(1210,139102516822164),(1211,1044947826982305928),(1212,77380144857966262831538351),(1213,1153060609002676412),(1214,1144046262788145329),(1215,2150145887743282344719585862893574),(1216,122060220784775),(1217,1040457422299537541),(1218,17047691390),(1219,8523595867),(1220,1139532766213980314),(1221,46733808001044),(1222,1148557008301629628),(1223,16711942240),(1224,1126021967331434643),(1225,16040058974),(1226,1040471),(1227,1040445326731427912),(1228,29140413816852),(1229,3557007380),(1230,4026966036),(1231,68723033743380),(1232,119688268305299409180672066),(1233,140752589611215),(1234,1639378441399312433),(1235,69827377725493),(1236,62126433763345),(1237,125908377215124),(1238,1040457422299799716),(1239,508960090515644448),(1240,65893393982526506971332754),(1241,6509953041),(1242,794672),(1243,434214),(1244,9445881522749001547998),(1245,32039670540121858879045636),(1246,563012082606874641),(1247,623995533130310267332200071364),(1248,4026966052),(1249,262473514794756239832910438421),(1250,563007134804353069),(1251,572010484829143110),(1252,454914145604223049),(1253,53332488618001),(1254,108308070047826),(1255,9335097462319832735945),(1256,140204444623079),(1257,9335097462319832735908),(1258,720662262109503621),(1259,57181517258799),(1260,1135006070667485236),(1261,1153060608063037614),(1262,3984965149814021595204),(1263,9003074085041039228997),(1264,69827377856604),(1265,9335174029560744943764),(1266,252566065287064973457032888324),(1267,454914145604149268),(1268,68723033915412),(1269,8389042196),(1270,4169401056556356993053),(1271,8389042208),(1272,9445854497300731732137),(1273,1148555905367113890),(1274,68727664943149),(1275,11878760480),(1276,16711483548),(1277,1139547611433148617),(1278,1842030525804879918),(1279,37783101313563761207640132),(1280,8412616116498780954676),(1281,968372886065676340),(1282,563017029335531597),(1283,1153061706769506511),(1284,53332488560657),(1285,67623992074260),(1286,4169432588350818664516),(1287,77380587638373577205080233),(1288,563000536661000252),(1289,4169419070955336572998),(1291,436895897662758932),(1292,382843355278901268),(1293,1085491218744918185),(1294,76473450461726243993059496),(1295,4464566976134219612168),(1296,8523595827),(1297,76472860107361394892087380),(1298,37480722248663321169739820),(1299,9445881522749001547966),(1300,47834460635158),(1301,33854018585804027250196524),(1302,76473450484242044314583200),(1303,563000534983155732),(1304,125908376854661),(1305,4868332964281059952613237246247048),(1306,2039860),(1307,936835043887792261),(1308,8892267485169968095374),(1309,4501275802401721557015),(1310,9298194951023394496617),(1311,1108007568553975958),(1312,563017031214342189),(1313,9298194966416557285481),(1314,1368117),(1315,1121527164670107874),(1316,68727664902197),(1317,563017031214735413),(1318,77077913376038260135502000),(1319,14430150837),(1320,9003056068993060470893),(1321,1318972),(1322,9335137992516583399625),(1323,572025877857533981),(1324,562997787881611284),(1325,9445818464106941358256),(1327,5030607103040759198264794079887496),(1328,9298194909241751249001),(1329,1108009218089869510),(1330,572013783833829449),(1331,69825498578976),(1332,314470321470415540720478142508),(1333,42374010735752115853511147258352115848),(1334,8523849815),(1335,807209142769176605302465347656),(1336,1153045213423935648),(1337,9445818456958974943392),(1338,1153054010859167904),(1339,1153045214363574432),(1340,563017031214735420),(1341,9076838540034976899143),(1342,117112082825397),(1343,633901773564549397697394901044),(1344,4686017992406793510957),(1345,8855473099851636269140),(1346,9076843046387410083975),(1347,8892344073304956895284),(1348,15053034108739421585474),(1349,4169432575156343152648),(1350,21103969166863673719620644271464857644),(1351,118211795779765),(1352,9445872500153832145056),(1353,98966516506653),(1354,1013430327111630998),(1355,1148541614467629206),(1356,8892371100950437871782),(1357,8560329696077853819015),(1358,1148541614467727510),(1359,4686017992406457950253),(1360,69827377668125),(1361,4464621031974131597329),(1363,1080990367829262441),(1364,8892371098750475092104),(1365,562996688168853533),(1366,98966516506676),(1368,3557031965),(1369,8560329695528098078856),(1370,1153060607123554492),(1373,8892407127547896733865),(1374,9445881522749001416890),(1375,77380661420849020725223623),(1376,8855473082259450224692),(1377,7583563793),(1378,8855464075059792781364),(1379,9372026978707803414633),(1380,9371972920119112179817),(1381,1026930674324349033),(1382,9298240002412830990441),(1383,1080990362527146085),(1384,98966516506685),(1385,1153054010859307215),(1386,140203907621071),(1387,959366237304963204),(1389,8412616116501197168692),(1390,9298185943824139755625),(1391,1024029),(1392,434205),(1393,16040059002),(1394,1466390),(1395,7047444454062500708488),(1396,37783101295547713162223652),(1397,4169432588350818648072),(1398,1108007568553976006),(1399,382843355748802580),(1400,633902378470275652120437309614),(1401,8523620443),(1402,123314603042287727034376258),(1403,8560320682276428357652),(1404,138003139313814),(1405,53332421550112),(1406,1139547610426384585),(1407,124804368728071),(1408,307042076661112988414421516332),(1409,180243),(1410,87970863448114),(1411,53332421550148),(1412,8523726945),(1413,572010485097603104),(1415,124809201172684),(1416,10134478942),(1418,2251609936497483573855380341899308),(1419,1148536116574019785),(1420,9003051565391419875492),(1421,572019281996062790),(1423,8523227183),(1424,1144034165945630846),(1425,4949482416688577983917176231100496),(1426,508960089911697440),(1430,572025879736918076),(1432,64383048427813251870597268),(1433,8389484636),(1434,68726054076475),(1435,8389361723),(1437,69827176046639),(1438,138003609215111),(1439,69825296998447),(1440,307042983687519092713074475052),(1441,37480722203630075017445425),(1442,37480832969660160073408558),(1445,8892235975917911220360),(1446,1139534415481462938),(1447,468429892288651341),(1448,468430992672219143),(1449,468430992873742368),(1450,3837386691975651647561),(1451,3837386691975785865248),(1454,393233),(1455,486445941273698372),(1456,468429892825489444),(1457,1450001),(1458,8523595835),(1459,1148550411634647206),(1460,1071983720276877513),(1461,9408924972110828986569),(1462,1548320),(1463,1026940575633997924),(1464,4501496501875354517541),(1465,37782953708079925550268453),(1466,4612172464368527114300),(1468,37782769240639187515318308),(1469,8389091360),(1470,631425591586668718407550746814),(1471,1040449725718405270),(1472,77077913371529712034717864),(1473,14966317181),(1474,8855473082259450339380),(1476,68725181653069),(1477,9408947493956987895931),(1478,481942341511979081),(1479,8523726907),(1480,1148557009576927420),(1481,1135026966690889852),(1482,1031444175731179726),(1483,70126110207819738898407560),(1484,2271899778577775274351287710793772),(1486,12064648055249806393410),(1488,981902380337037398),(1489,2576128491365168170659189658861612),(1490,50583642480708),(1491,76473561164678446676459677),(1492,9003096602489420095684),(1493,8560329699926614810760),(1494,8892371093253386739848),(1495,9150670547930928717944),(1496,1080990369707925609),(1497,653663775765798617456075390980),(1499,122408425186410819356295234),(1501,140754468757692),(1502,70126220933327874010955926),(1503,37783101295547713162223684),(1505,1148538315932745878),(1506,8523620374),(1507,8560226111637156855941),(1508,68727060406304),(1509,70126110207819738898301060),(1510,74357498236005667501834374),(1511,594281344819665938696702656648),(1512,604186074354943536044875022504),(1513,1044949476249747589),(1515,7674750867053080666247),(1516,69827377897575),(1517,1080990362929848399),(1518,7564011834922329342097),(1521,3837359659931050475552),(1522,1842000837849948164),(1523,3154378774),(1525,8855464061865653248028),(1526,1067478469435760772),(1527,123705862881296),(1529,18611402971251436539972530031500501053),(1530,68726255427661),(1531,68725651497020),(1533,6912622639),(1535,468430992672694351),(1536,896273505820680260),(1537,2576175535806744140762250765238294),(1538,563003285440069692),(1539,53331683303456),(1540,140202431144134),(1541,88255422209552704338296836),(1543,122608969900183),(1544,8560329699926145007752),(1545,53332622876701),(1546,123709957996689),(1547,9445746393866841956512),(1548,572025879736934494),(1549,905315893877219460),(1551,122601385640006),(1552,1153060609606951141),(1553,4612194982366663966773),(1558,1067410293070250052),(1559,1080989266169765993),(1560,896308694622478468),(1561,508966138500882449),(1563,69826572509281),(1564,138549740429406),(1565,1260136400224025753728053108804600303204999200),(1566,14965989461),(1567,1035937876733272169),(1569,1080990365681393769),(1570,1080973873006977129),(1571,92369514045574),(1572,8855464075059792781399),(1573,9003074085041173471396),(1574,1108003720128938134),(1575,136905171460325),(1577,134154848739524),(1578,3837377684775725768740),(1582,68725651120160),(1583,52232909922324),(1584,1013429776953188487),(1585,1044949476249747625),(1586,134154714497157),(1587,136903493566597),(1588,74357498236005668240351430),(1589,1139548160517644476),(1594,8855473082259047522356),(1595,1237045),(1596,1153054010859307209),(1597,117111478526085),(1599,53332622778385),(1601,9076811512392852299977),(1602,9076883578784056991945),(1603,563000534513369133),(1604,6510051357),(1605,6509994013),(1607,508967238012313617),(1608,9408884439714182586569),(1609,87970997764105),(1610,138551150149807),(1612,981897982155915292),(1613,3984965150914137202761),(1614,9003096605238333579460),(1615,1108007568553951285),(1616,9445746393866841620625),(1617,9445881521099398504670),(1618,1108003719927685270),(1619,1148557009375518910),(1620,138003138920575),(1621,140754200355045),(1622,1139547609218302100),(1625,1148544913002610895),(1626,8388870173),(1627,8389402677),(1629,9187518998432538239112),(1630,1153060607123661005),(1632,1108007568553951367),(1634,936859236700815493),(1636,9187577559523157352663),(1637,9335137996365948010660),(1639,140752589668509),(1640,77380587588826833404698824),(1642,9335137999112780685444),(1643,8781695141207319584934),(1644,633902378359595187678180262094),(1645,69827377766487),(1646,81917643235378),(1647,1139527817807634633),(1648,1139528917520589001),(1649,1108007568822427783),(1650,139102516822173),(1651,139102651064477),(1652,9335137996365679403184),(1653,14966317166),(1654,1237042),(1658,3099323249499784232966),(1659,125908377288905),(1660,1139548161054703677),(1665,563003285574426644),(1666,139102583947432),(1667,6375833623),(1669,131957302001805),(1670,905316444572663956),(1671,140752589545632),(1672,114905475432480),(1674,1450016),(1675,1153054010859307153),(1676,139102651064468),(1677,64383048427797858506407997),(1678,123314344747336099095494722),(1679,810716660591591531),(1680,1085491218744680517),(1681,454892702778163205),(1683,1153060607526084765),(1684,1153060606586691772),(1685,4058752127208774099017),(1687,1148550411231879313),(1688,1144032512986611838),(1689,463918595878494230),(1690,1918587496001439842308),(1691,139652338819167),(1692,1080989268317249641),(1693,7010555477762455486575),(1694,901257829432703996034072281156),(1695,1450044),(1696,9408852905719624155286),(1697,9445818456959444689056),(1698,508963937866604583),(1699,20605326119329653072614739004164243522),(1702,134705074331846),(1703,1040455223679312073),(1704,8523726870),(1705,68725181423645),(1707,4464566973385440542788),(1708,1013429776952729733),(1709,9335034403677772824780),(1710,53332622811168),(1711,1116979029250982008),(1712,17046528094),(1716,4169459613798484222000),(1717,69826371133527),(1718,1008926177124515936),(1719,77380587593335931865243849),(1720,262470492037476332790507159556),(1721,6912647215),(1723,999917325514866823),(1724,4686022496006420889679),(1725,103915929854108),(1726,55528894382125),(1729,119860593524904),(1730,16711483479),(1731,1067476821644779680),(1732,262470492295739760873408970758),(1733,68725987065941),(1734,14295834757),(1735,896324634722041929),(1736,9999654948),(1737,7583686688),(1738,9076870068535266394247),(1739,1044949476249747601),(1740,314474553411819013518708391980),(1742,309519165997544756919495245870),(1743,4169428079254102941764),(1745,76471790025011701868167220),(1746,13429734148748914237484),(1747,9999712309),(1749,393245),(1750,60150036978055297937506438),(1752,8523595814),(1753,139102651064516),(1754,139102651064453),(1755,62128917299273),(1756,9408852910117267865652),(1758,20771337597365468786936038550950920238),(1759,3209967671400791711748),(1760,3394583752918373408805),(1761,68726725238869),(1762,8781690632659889864870),(1764,279808000370424893023302664236),(1765,1035947774888738918),(1766,69827377856572),(1768,12684795957),(1769,279807395833728110513388732462),(1770,3837386691425090527264),(1771,14295400517),(1772,454910297112125460),(1774,572024229798355023),(1775,68725584339012),(1776,2150098843603384418180325745795078),(1778,770135),(1779,963869284827635764),(1781,68726724976693),(1782,14647012043646870560774),(1783,7583793197),(1784,8389533741),(1786,436895898468458528),(1788,2292174755704676234238832788545585),(1789,47834259169287),(1791,32040297616812779986280454),(1792,468426593351049284),(1793,794711),(1794,4026769425),(1795,1085491218744901801),(1796,563017029469773901),(1797,14647012053542475210756),(1798,69826572509243),(1799,981897982156111924),(1800,9003096601389706879145),(1801,1085493417432424617),(1802,1067410293070004260),(1803,69827176570927),(1806,59243416400319521383055493),(1807,68726725247029),(1808,67623992074276),(1810,92369446740029),(1811,30225580730828577084424198),(1812,1819512527668027438),(1813,563000534983155748),(1814,37782953708079374922121269),(1815,8855473082259047522391),(1817,572019282331631663),(1818,77380587593330982787858601),(1819,8301940149613669564564),(1820,10773348928149528936452),(1821,628947897750361596845895303334),(1822,76171182104311845520310405),(1823,5111761501465224958596606862622853),(1825,20605184107795874617124120365495451668),(1826,1139548161390158012),(1827,74357830281905344559308966),(1828,9150598490336890331256),(1829,1139543211976687761),(1830,1139548160853319905),(1831,74357719601440902302277839),(1832,139102516387987),(1834,4686022496006420889647),(1835,563003285440184340),(1837,1013408883009814544),(1838,4564059680513210906810829341589556),(1839,50583374045252),(1841,9335128966624020021405),(1843,1148557008704381135),(1844,1085493418036633764),(1845,4990069519723467428909853051265186),(1846,563009331076177940),(1847,572025879736918069),(1848,1044961022799683717),(1849,1139533859148005463),(1851,3136216737647807332357),(1852,21103786620225480697436294949256937516),(1853,2535563671855448907461402672087084),(1854,277331515939669825596911108140),(1855,9335183032362221281449),(1856,7584096273),(1857,837766848812695697),(1858,941309501624598596),(1860,34156176262752335741722694),(1861,1157564208629399648),(1863,8302016732800721682577),(1864,1153058410315161801),(1866,8855464099249048592480),(1867,1819516378978623520),(1869,139644487000149),(1871,981897982156275784),(1872,1035953269896061033),(1874,1103503969194827933),(1875,74357719601440902301991080),(1876,1139544861982810300),(1877,1035920279111114825),(1878,9003096605238333579428),(1879,860291444757594268),(1881,1153060609606852813),(1882,307042076661112990063823175724),(1883,1108010317802823878),(1885,140752589553821),(1886,1000287592003346619396503273478),(1887,9335083938325132976273),(1888,1148557008570163388),(1889,1139543211977023645),(1890,123709957939345),(1891,76473561164685593502040221),(1892,9187577554574884798590),(1893,8486484173537817460935),(1894,8302016732800855900305),(1895,1013429776953188485),(1896,9408924972111030116527),(1897,720658413684662405),(1898,8486204891529061244949),(1899,8486313007608073199637),(1900,8228234233164321685644),(1902,1026930677478531177),(1903,279806488733480985624857280541),(1904,954878033323925636),(1905,1026935627428962436),(1907,32989308690452),(1909,3557138452),(1911,1153060607929049303),(1912,4464621033075992297545),(1913,1031444175731146949),(1914,9224371949235441213587),(1915,69826572460111),(1916,9372026963314640625769),(1917,92368641335345),(1918,609136323133350497794323972231),(1919,1008923424519667808),(1922,594279229125618077256545206416),(1923,17047126103),(1924,1076480171736342663),(1925,9408884439714182652111),(1926,76473708774696121551028412),(1927,1139543211977121952),(1928,9335079439124156481736),(1929,139652204519508),(1930,1139543212379906212),(1931,633901772974222060490687414333),(1934,12819316903),(1939,74357129229031411410845828),(1940,77380661420846272550281435),(1942,8892375592454497812616),(1945,14698586293),(1948,1121530463808970977),(1950,65894242622850078675615876),(1952,6912925769),(1953,15033761879),(1954,436891499951816733),(1955,14295793821),(1956,981899631222128785),(1957,92919201955868),(1958,1031441426616492201),(1960,9003056068993060839629),(1961,8855473069064907989020),(1962,8855337961076086874140),(1963,65894242622850079749456006),(1964,9371981927318366920809),(1965,8486403092796035375156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x312a1b3ce2f01b1 0x312471e819906ba 0x13dc17286f106ce 0x25dc1f7840903fa) (w 0x239c18e84a918c6 0x3434082810d1452 0x67c06c854b082e 0xcc413d80850d02)) (q (w 0xd9e53088d686bb 0xcfc63a8bb10b1a 0x251438482ef06da 0xd7406a80e701e2) (w 0x67c06c854b04f6 0x31d21aec331010a 0x3d4c1b38aab04f6 0xcc40cf841701b2))) (q (q (w 0xbbc086445986ba 0x127c06a84371a1a 0x3642a5841714b2 0x9ec415410d8662) (w 0x67c7a5810d0bff 0x267236cc35d0662 0x239e3e5883101be 0x3434082824d13c9)) (q (w 0x163406a80db01c2 0x67c1a786d911ce 0x1164295835d0662 0x2b340868bea88b3) (w 0x67c06c835d08b2 0xdb418e8910821b 0x105c24f843705de 0xcc404280d90a96)))) (q (q (q (w 0x2fbc41889a886bb 0x5e40b287c71e96 0xd7447385fe88b3 0x67c086817908b2) (w 0xc74489410d8662 0xd760868a1b0663 0x11662df87711cd1 0x16360cf835d101d)) (q (w 0x10dc21c8b331385 0x16562ca8d1e8bff 0x114a36cc3051751 0xd3c229c4c71ac2) (w 0x1a2c70486c50a56 0x163425e8417071a 0x370c5f98ba4897b 0x105c1bb84890b3e))) (q (q (w 0x54174891686ef 0x1636590801f0036 0x152c2c68c911021 0xd74282810d01b2) (w 0x3a9a2cfc4bd001a 0x1dc63158541042e 0xc1436c867108b1 0xd7408684070b3e)) (q (w 0x1b9c34f8f2888b3 0x5e461e84f48b3f 0x204236cc10d080e 0xd7425e84590b3e) (w 0x2b7c3e64459821a 0x26540cf88df0db2 0x1b663738c78897b 0x12f625e84cf021a))))) (q (q (q (q (w 0x2502473ca6d1021 0xc14426452d8a5a 0x286c7038c79059e 0x265446f86e7089a) (w 0x1164086819f101e 0xc1456a8d82859f 0xc7450d88cf1022 0x43420b84510a5a)) (q (w 0x114606c82cf097a 0x1b9c0bc84c70f99 0x101c24f84f309ea 0x12f625482cf021a) (w 0xe7435982af1b7d 0x28a41a683ad0bfe 0x23c18e806f124a 0x10dc177802d119e))) (q (q (w 0xddc22884bd0872 0xd3c2a58417089a 0x1164283810d0c0a 0x3b5a167c0d9059e) (w 0x41406a8e3704f6 0xc741778a29128a 0x11640868a1b1c0e 0x11641678805059e)) (q (w 0xddc2858ba4859f 0xd3606c84891b86 0x364167835d1d41 0xe34704845286ef) (w 0xd3c20b834d0d16 0xddc295810d0c0a 0x307c279434d8d8a 0x1b9c3138847063a)))) (q (q (q (w 0x203c1a688110bd6 0x105c0cf842f06ba 0x43420380d90a96 0x1502086c377059e) (w 0x19ec32989f3042e 0x16342ae8b6e859f 0x7ec1fa84011d3e 0x1b142a585eb0b3e)) (q (w 0x73a0ecc1d90dce 0xc5c00780350372 0x384c0cc86310802 0x30fc42282430b82) (w 0x1b9c2a581d703b2 0x3b7476889f2806b 0x17ac29d8ca30dae 0xf2a0dcc6e7001a))) (q (q (w 0x24147ad41d987ea 0x30f40dc8c3f04f6 0x43406c842f006a 0x21c42af88d6806b) (w 0x14744e687188373 0x34e434087471aa6 0x1c2218bc49f0376 0x3ac15c434d802a)) (q (w 0x93428e86710336 0x34e434087470496 0x3ac087827681d7 0x15140d281b30362) (w 0x6e418b8f550662 0x34e40dd85050cf6 0x67c00680350e8e 0x3642a584170d02)))))) (q (q (q (q (q (w 0x9ec1934035821a 0x3ae53680351022 0x3ac01a891511bd 0x7d44e04035833e) (w 0xe42075c2b11b9a 0x1f742058d4f060a 0x1ac2086c6050a56 0x89a087c68d08da)) (q (w 0x6e626986e11a9a 0x37d2158c19f10f1 0x4543c242b987b2 0xa1c13a43178226) (w 0x14142b2893c864f 0x134c25f43318cfe 0x19f42698cc086bb 0xe3637686be86ef))) (q (q (w 0x1dc214bc0ed052d 0x14fc0d0819b1dc2 0x327475685050cfe 0x3322228c6710ac2) (w 0x100c6e544538aea 0x29dc65084fd08b3 0x3d443d448982f6 0x1bac244888d033e)) (q (w 0x67c097887a8913 0x13f453b8a22897b 0x339c43d44bf82f6 0xa0a285c4bd111a) (w 0x52407980af1d06 0x6402a805b1aee 0xb0c3f8405588c2 0x454481838f1042)))) (q (q (q (w 0x1bac2048055020a 0x4ac53b84f5025a 0x22343f384cd169a 0x116202ac17b033e) (w 0x17241d5412b87ee 0x272421b88ab05de 0x23ac3488bdb0b26 0x22e442186cb0d9a)) (q (w 0x52643383930d4a 0x1d8411a83e90c2d 0x2f6c39689631ba6 0x1b2c36686910bbe) (w 0x137c45c884316ca 0xd3c46188bd0146 0x52475f88ab1762 0xe4c04486eb117e))) (q (q (w 0x13f425484d11b96 0x230c02a812b09ea 0x4ec26f8e4b06ba 0x1560cf888d02f6) (w 0x28e1fb84d109e9 0x12fc375850b117d 0x122432d412b80aa 0x4bc45f86eb1c96)) (q (w 0x15443d812b111a 0x5ac16a405582f6 0x1a6c35e82990257 0x1543cf8d0f1b96) (w 0x12f445f86eb0c36 0x5341be4149911a 0xfbc1fa8cd113c6 0x52427781431b96))))) (q (q (q (q (w 0x12f445f86eb197a 0x526446819f10f6 0x192c18c89f11009 0x391455a837d1a52) (w 0x52427e80ff029a 0x21ec25e88bf0dd6 0x24a20a4c88d033e 0x193c30281b50ae2)) (q (w 0x1bac0a4844513c6 0x12f443d88bf0c36 0x22f20a4c88d033e 0x2a44200829901a2) (w 0x5e427e8d0f1b96 0xc6677780550f3e 0x2cf422f83fb0695 0x1954325838109e6))) (q (q (w 0x52618c814886fb 0x22f418cc23716b9 0x1543cf81490dda 0x5261da824880ab) (w 0x9261d983b11281 0x203a1d5c2a90255 0x15fc66443b38c3e 0xa3e1478d4c87d3)) (q (w 0x275222cc4011725 0x33c474448980f6 0x13be2128cf6897f 0x142e36a803511b5) (w 0x142e2858e03114d 0xc9c296c1ef0e7d 0x5bc16c8be705aa 0x106420d8d88864f)))) (q (q (q (w 0x26d22b8c43f0872 0x2a72296c4f10a5a 0xe6a2bac1130856 0x153c5af439b971e) (w 0x37641cf89ba8aff 0x37322c6c2f5087e 0x272a0eec5b303ba 0x36e427b45c187ce)) (q (w 0x298a2ffc6e714ea 0x11f230dce0f0696 0xc44221447d846e 0x76c10189b08623) (w 0x76e22188fb05ca 0x114a101c245047d 0x191c147423f8cc6 0xfdc29a861a848b))) (q (q (w 0x148a147c9390806 0x12e44b142e58746 0xcf40408dac88a7 0x2f1a30fc4610c37) (w 0xcf4474878707fa 0x1184004842b0bb6 0x1e1a32dc7d508c6 0x1a6437b468d81ce)) (q (w 0x1cfe6c5881c8e33 0x2dec43584531b15 0x116a229c16f15f6 0x12a45c1882b081e) (w 0x103e269882d09a2 0x116e06581d508b5 0x22843564843905a 0xb642db820b041e))))))) (q (q (q (q (q (q (w 0x2dec62e896316a6 0x3b4a423c7530eee 0x83c29c484d81e2 0x163a29cc2d90416) (w 0x22e628f8527033a 0x233e40e808313b1 0x141429f8d8f0a3d 0x24462ea8ac10cfe)) (q (w 0x351c36486350729 0x204c28386691222 0x20ac579805f1032 0x1672488c82707c2) (w 0x233c40b882707c2 0x6f44154913903a 0x8ae115881c922b 0xe5439587730b69))) (q (q (w 0x181448a85070456 0x206440988231226 0x2bcc46788170c42 0x8ae093881d00be) (w 0x16d605e8b511b11 0x9d40d682551b11 0x155c27f85b504f2 0x15e43348da30a3e)) (q (w 0x10dc40f891905de 0x1fd441189c90872 0x20ac51a88291032 0x944dd44398c0a) (w 0x16d61aa835707b2 0xc742988a991041 0xe4c4904913834a 0x204c411877f0aae)))) (q (q (q (w 0x181440b8a351052 0x16d4489881e8eff 0x36242b8877f10b2 0x9d436482130096) (w 0x18f431a841b04e6 0x188440c88230872 0x17c57988cf102e 0x8ac093882b103a)) (q (w 0x9cc12587128873 0xd040d28e0f0b6b 0x244429f85410b92 0x19fc28285670cd2) (w 0x21642ea8ac1103e 0x209c28e83e11de2 0x49c415822b0872 0x17c31088190fea))) (q (q (w 0x28d441488cf102e 0x3b1c7354127903a 0x19a433f8505088e 0x157456d8f5b1232) (w 0x1f542a5851d0abe 0x20ac40b8a351052 0x12ec5b2852c8457 0x124424982091046)) (q (w 0x49c02f8819103a 0x2e9c73f86c08873 0x1f543348439058a 0x1ec4248882b0fea) (w 0x17c40c81270926 0x124441581bd103a 0x17c40e81271032 0x20ac2de81bc8873))))) (q (q (q (q (w 0x15e40de452d8922 0x1244415852d0872 0x20743fa81271032 0x89440f41bd80be) (w 0x124c3d8822b044b 0x1fd409388190922 0x10e6467881d00be 0x123c21c856703e5)) (q (w 0x124424987b10456 0x17c3fa81271032 0x20740de8a351052 0x7ca21cc8cf102e) (w 0x7ce51a88290a56 0x2c640c2816502a1 0xbbc3898a67025a 0x2ac1aa8e0f058a))) (q (q (w 0x150418e83410362 0x351c2e485d50a7e 0x14142238ef71222 0x7cc410867f0d9e) (w 0x204c3ea85070cd2 0x8ac4158483091e 0x206424884930f62 0xf8402f87f5024e)) (q (w 0x205c40e81bd104e 0x8ac1128439119e 0x49c24884930f62 0x20743fa805f1032) (w 0x336c41540ab919e 0x2074055881b0b9e 0x2072055ca351052 0x5cc65a41279c06)))) (q (q (q (w 0x124449684e882a3 0x206440e80831056 0x616093881b00be 0x206439f845b1055) (w 0x20b4093881b00be 0x36dc41341bd8156 0x20740c28817037a 0x206c0558842830b)) (q (w 0x2b416f41bd824e 0xbdc034822d0e1e 0x16c1aa83591466 0x10c1f0831d0686) (w 0x2bac012843a815b 0x41c68e8d890e0e 0x1e1c02184b9064e 0x204c41184150856))) (q (q (w 0x20742418491030a 0x49c40d805f1032 0xc9c0858d8883e7 0xd543c380bb0972) (w 0x7cc234831d015a 0x20b433e88231406 0x1ec40c284a90156 0xf8451a88290a3a)) (q (w 0x120c2488827102e 0x206c02f8819103a 0x1fd43c8807f024e 0x2b9c53586da815b) (w 0x1fc404382c50476 0x2b0c3c8807f015a 0x13b4248882b0d32 0x1fd43ea881707c2)))))) (q (q (q (q (q (w 0x12a4055882d0cfa 0x206c02f8819030a 0x209c40e87b1024e 0x124462e8452815b) (w 0x208c05680831056 0x209c6c988191026 0x2074093881b00be 0x5dc7408790815b)) (q (w 0x20743d88827015a 0x2c1c5f38dbc815b 0xdd432d82ef020a 0x1fd440988230b06) (w 0x12a4055882d0cfa 0x13b41d883cd10d6 0x2b40de882b0922 0x49c40d805f1032))) (q (q (w 0x11a205dc185103a 0x19f41e2809912c2 0x61425480ab105a 0x266093881b1406) (w 0x258c02d82090141 0x264707846b1786 0x1d405c8a030112 0x1fc0bb82471472)) (q (w 0x2ec40b83e30f22 0x21ac27683cd0762 0x20ac2488b3718ba 0x208c3d880ad037a) (w 0x20b43fa881d1026 0x17c40c81850156 0x20aa03ac1271036 0x26603a81bd196a)))) (q (q (q (w 0x20c055c3211055 0x209c27683e1102e 0x207403a84930132 0x49c40d805f1032) (w 0x2662ff8075925a 0x5e455685f11055 0x146204cc0750132 0x2a4c41586ed0286)) (q (w 0x5e420787b100ea 0x2b4416a40ad80ea 0x5e405685cf1056 0x28d4414807502ca) (w 0x173c3768a7e815b 0x2ee03a8a351052 0x28ac47f84c11805 0x49e5bd894717ce))) (q (q (w 0x155c1cc831d1529 0x2dec5158963020a 0x179c0b5822f024e 0x251c47283b90d16) (w 0x1034543879108d6 0x204c4118b8309ea 0x2ec415860500ea 0x17c40c8a351052)) (q (w 0x1a32093c099105a 0x117419e81230912 0x101c50d808509ea 0x2ab403a8127102e) (w 0x206a05dc0bb1056 0x26441680bb132a 0x2a3204cc7f5015a 0xad426484c101ae))))) (q (q (q (q (w 0x205c48788e50546 0x26441388131046 0xea056c49f0d16 0x207c56285a71cba) (w 0x20ac21284450cde 0xf3404c88270b9e 0x20a440d80351032 0x76a01dc075146a)) (q (w 0x19bc3d8829702f2 0x2a8c2d3881f08fa 0xfbc3c88817046e 0xe8401d8e0f1272) (w 0x206c01a88190886 0x209c2e7882b00ea 0xee51a88290132 0x3d42e78aad1055))) (q (q (w 0x206c01a88190076 0xee03a8a351052 0x173c41583151559 0x28d4414803b00ea) (w 0xec2548de48077 0xc64413403b9036 0xec05dc7910132 0x382c1ac403b905a)) (q (w 0x298c3c3831d0046 0x94c49c872f19c6 0x37c43c88d4504aa 0x15d418c827904ea) (w 0x208c14488170a3a 0x19f403a84d31026 0x264413882d0076 0x49e1e68a351052)))) (q (q (q (w 0x19f403a8409051d 0x1e420c2c82d0076 0x209c09381850632 0xe2c17c41278132) (w 0x1d42698c14830b 0x2ec093882d0076 0x209c22b84f68177 0x20ac04c86e109a6)) (q (w 0x20b403a803b0176 0x89c3238a9c8177 0x149c0e487f4824f 0x361c1d0881f0a3e) (w 0x8341e68e0f1426 0x191c32c831d09ea 0x5e454e8a970012 0x19f42698099104e))) (q (q (w 0x2ec08281891032 0x6f603a882d0076 0x205a0e4c17900e9 0x12fc54b41bd837a) (w 0x1f540e481bd0012 0xec33e807509a6 0x6f605d8105105a 0x134c3ea86e1024d)) (q (w 0xec05d81050cfa 0x1ec40558075105a 0x6946e2403b837a 0x5b42ea8ac104f2) (w 0x173c41380751aa2 0x20a4041851d0076 0x2ae4158099146a 0x209c03a816d08c1)))))))) (q (q (q (q (q (q (q (w 0x20c28e803b0b9e 0x26451a88291056 0x2782055c0ab020a 0x9e205dc607086a) (w 0x371423081a5020a 0x21fc56241278baa 0x26451a88290a3a 0x2e0c09341bd8076)) (q (w 0x2aa093c0ab0076 0x49c40d803b14da 0x7264a3803a824f 0x2645c281270156) (w 0xea055c03b0156 0x41458141279bce 0x194012812301c6 0x35403a87b102f2))) (q (q (w 0xd6405d835683b7 0xec055831d03b6 0x39ea05dc099104e 0x185c21881ef166a) (w 0x17742ef8dcd13c2 0x9d402289ba83b7 0x76c6ce8253166a 0x5841ac835505ee)) (q (w 0x5e405d86370306 0x239425485df00ea 0x17743ab87150f62 0x204c4118099104e) (w 0x2ac18e803b0732 0x206440b80ad0982 0x2394093805f0676 0x2b601d852b0156)))) (q (q (q (w 0x13bc5ca84270f0d 0x206c01a88191306 0x6f405dc337067e 0x2b43fa851d158a) (w 0x26403a8a351052 0xcec05d40ad8156 0x20a43fa851d158a 0x2ac04c8075146a)) (q (w 0x2b605681c88177 0xf341f28e5b09e9 0x264413803b02da 0x20a42e78083102e) (w 0x2b441580bb146a 0x115c413412780ea 0x11e20b0c0750132 0x19a417784110746))) (q (q (w 0x49c1aa8a010a0a 0x5b40b084f5063a 0x209c01d805f1032 0x2ec04188170132) (w 0x28d441485cf0682 0x1d4056882b0156 0x2d343da87128307 0x58427a81831272)) (q (w 0xd5450086690a0a 0x19fc40c816d024e 0x20c2e7881700be 0x1d405d80ad1056) (w 0x209c51a88290076 0x17e055831d0132 0xc7429986330d91 0xec56088210156))))) (q (q (q (q (w 0x20a404c805f18ea 0x155c1ad403b946a 0x35c294826f004a 0x258c399843f1712) (w 0x2dec16c8b3b1cf6 0x41c085815d1b12 0x132434585e7128e 0x258a02fc8e50982)) (q (w 0x18f41298213140a 0x251c02f827504f2 0x1304264868b0bce 0x7bc58a405f91ca) (w 0x2bcc5b28d5d09d6 0xb6416a8b09167e 0x1a64726407582de 0x2661da85328107))) (q (q (w 0x2e82055c4cf0285 0x6a056c4cf09aa 0xa2a05dc5350986 0x13ca093c69304a6) (w 0x1fc14141438dda 0x4bc15841618246 0xd5453d861482db 0x36d407487088307)) (q (w 0x11ca0dec42312ea 0x142c44241c9822a 0x135c0c241db912e 0x6a44eb8214830b) (w 0x8520f7c2110bc6 0x8442f181a9163e 0x4bc0cf88808353 0x135c4c8896883e7)))) (q (q (q (w 0xe743a4420d8d3e 0x38ac359850d0423 0x18d40708437190e 0x934248892b145e) (w 0x8961c38956842b 0x1f3c19d83f30e11 0x6a46ee89628457 0x19f426b8008846f)) (q (w 0x95607387088477 0x235a137cc4301b1 0x13441e541f383e6 0xd44434289866a) (w 0xd43dc428f9132 0xd442742a38f76 0xd443d42b19742 0x37ac4b142b5911a))) (q (q (w 0xbe625e888c85bf 0x222a190ce731111 0x10b400f416d82da 0xd0e2e88bd0864f) (w 0x521bac6eb1ddd 0xa5c13e43138626 0x100c27e429798f6 0x119408e8bce873b)) (q (w 0x14c19d865908be 0xab439a43cb8cee 0x1ee40cf87ba87c7 0x103e2488e5e87e7) (w 0x10b60cf8d030a15 0x314a218c5a713fd 0xc4400a44398cca 0x150c784836e8623)))))) (q (q (q (q (q (w 0x290416f444786da 0x99c085897e85bf 0x934002890304c6 0x4140d28bbc84cf) (w 0x1072229c903136e 0x169c21886370866 0x454384441d8ab6 0x21e409a87be88af)) (q (w 0x5f477d82d888b7 0x334427e445d82ca 0xa6477d82d288d3 0x343c6c18a910806) (w 0xa541ba89531d76 0x1bac34087fd1a0a 0x2bf4405845d08d2 0x1bac51a8cab0d5e))) (q (q (w 0x5e45c184f688bb 0x1ff4487849f12a6 0x1bbc4e88929130a 0x1a04154880b0ad2) (w 0x263c22e86d50cee 0x115c47c44698502 0x199c79c880a88af 0xa044c784690076)) (q (w 0x1a0c0bc803688d3 0x14142b18cab0a42 0x2cb42d288030cc6 0xec154868b1492) (w 0x267406a86d504fe 0x11a413f803b0552 0xa044c7845d0daa 0x8c40258de088f3)))) (q (q (q (w 0x26dc13a826304ca 0x93400282d31be2 0x133c76644bd8552 0x5f427b84fd1a1e) (w 0x292c34784bc8987 0xec65588071006 0x11e44c286e504fe 0xa0422e86d508d2)) (q (w 0x724173445d931e 0x25b421c8c6701d2 0x20460844698846 0x137c140856f0796) (w 0x44c47c447988ba 0x474232445788ae 0x14c19d8cbb0cb2 0xa04405411d8cee))) (q (q (w 0x14362128444897b 0x14662d38dd716e9 0x2a6a28ec2811005 0x32dc51a4527950a) (w 0xb4a2b4c45d0a5b 0x24bc36a45cf8416 0x14762b4851d0ac6 0x117428e8b091309)) (q (w 0x313c401451d8baa 0x111228ec2810a3a 0x15a436a45638cb2 0x17fe4da845c8be3) (w 0x45408987f10a05 0xd6c0bb80650246 0x5bc16a83e10532 0x11742ff8efb0ff6))))) (q (q (q (q (w 0xbd43fe45ff8502 0x1b7411346378ff6 0xa0431b851c8cb7 0x156c3fd45ff8bfe) (w 0x202c28e82810bfe 0x17fe2f886af0502 0x12f62f886af0979 0x1ff43d7817313d9)) (q (w 0x11742ff84bd0502 0x3423482810ff6 0x4540a9847288d3 0x1ebc07380f10a06) (w 0xa043fe8637142e 0x117423480d50a3a 0x3a40e4870882a7 0x11a40a9842301f2))) (q (q (w 0x1ffa0a9c5f10d5e 0xa040a98d05036a 0xefc52341538be2 0x1964181835f0036) (w 0x3d1c07a850d052e 0x54c332856f19ca 0xa5e64587ae836b 0xec140845d036a)) (q (w 0x27ec140880b04fe 0xa04407867702a6 0xf2c68241b58ad2 0x1abc0da845d09be) (w 0x17c40a9856f0502 0x2e5c19f8dac84ff 0x117a1afc0810232 0x2f2c6c180391db2)))) (q (q (q (w 0xcec08e84790cb2 0x5dc1af8d0500a6 0x6d428e8507001a 0x9fc0408ab30d5e) (w 0x15bc14086770be2 0xa5c22e405382a6 0x14e51a80530502 0x2d208ececf17a5)) (q (w 0x2d64be86010452 0xfec1f78c611ead 0xcfc542836c82a7 0x9fe00a8f3c836b) (w 0x111a14bce25101d 0xd321afc05100ba 0xe721a6c01f0036 0x100c18a439d82f6))) (q (q (w 0x111e39e84608797 0xf1e1a0873d078d 0x26e2223ceb7088d 0x9fa22ec5f709b2) (w 0xa6c6ff427f8036 0x11e62f286cc88d3 0x6946ff82091c75 0x96419344bd8a56)) (q (w 0x120406282e684b3 0xd32062c44118ca 0x133c1a6432787f6 0x14761ce84f71a1e) (w 0x190c6a68abf0489 0x243c09f8264848b 0x4fe157824d196a 0x99213dc27b0075))))))) (q (q (q (q (q (q (w 0x2bda0c5cb750316 0x62a2b4caef05de 0x1a1a2b7c5a70e72 0x20022f2c6610dd6) (w 0xaa42b745f19d92 0x199e33c8a628bff 0x360a33bc0531d55 0xe766508a77073a)) (q (w 0x13dc1fd84cd1b05 0x1112341cc1709fa 0xf634d866b007a 0x202c3758c371001) (w 0x204402988050dd2 0x360a346c80f0dba 0x3bcc21c468f89ae 0x1abe07a89588873))) (q (q (w 0x360a367c4d91b05 0x30bc1fd83ef09de 0x13da277c80d0e8e 0x13f41fa8d83099e) (w 0x15ac66b470f94ea 0x1ce61c98d828e67 0x173428180ef0345 0xdc428f89bf0066)) (q (w 0x19bc18489ad0a0a 0x152c6178c4309de 0x12ec03a40ef901a 0xd94180868e80eb) (w 0x68e33e87d10196 0xd9640280531019 0xda41b88e711861 0xc2422084270cb2)))) (q (q (q (w 0x3bc3a343698cde 0x17362b58a4c81df 0x108c58b89431b05 0xa5c52b468f9812) (w 0x1ebc14b88e08e7f 0x1dfe07982828e93 0x1dfc3c3cadf0f5d 0x1a9414b899d146a)) (q (w 0x27ac01d479181aa 0x1e4606a879101e6 0xaa4080c1010075 0xe723d8c6a5052e) (w 0x29d46c1439d82f6 0x10040a147d594e6 0x17cc4bc86d28287 0x14b6296880e8da7))) (q (q (w 0xea24cc499145d 0xaa451740f381e6 0xe2c26b825a8feb 0x204e2e1838c84b7) (w 0x205e4b28299052e 0x177e2ef8b3b0c29 0x2066466812f10f9 0x35ac4758531138d)) (q (w 0x29240f68e209037 0x1d9e152876705b6 0xea40ec11516fd 0x9c401d40fb81f6) (w 0x3de07b803a84e3 0xea336c66d0075 0x19c401d46738ce6 0x9ae135803a8ce3))))) (q (q (q (q (w 0xea12bc2570075 0x68401d419b8336 0xa0e12e82828343 0xea164c25d0591) (w 0x9743da42c38586 0x207e53e803a8f6b 0xea410ca8f0075 0x2b5c01d42bb8576)) (q (w 0x195e32b803a9047 0x3252099c1330075 0x974005482784ba 0x20a6527803a8017) (w 0xea081c1030075 0x9746bd482b9a4e 0x78e0f1803a905b 0x2f421d4c3a90075))) (q (q (w 0x97450e484384ba 0x21ae12e8eae909f 0x1ad243fc25d1e0d 0xb0401d46b584ba) (w 0x80612e82008583 0xda0a7c25d029d 0x9742ca403784ba 0x106020803a8b2b)) (q (w 0x16621b0c3610075 0x9740ff459984ba 0x1d1612e874483ff 0x2a4a0fec25d03f9) (w 0x3ccc01d48cf84ba 0xee228803a9223 0xd0a0b0c25d02c1 0x262c691425d84ba)))) (q (q (q (w 0x14c43d42fd85fa 0x395416f43439106 0x1a2c2d38d791b86 0x38473b826885bf) (w 0x1b6c38c86d688a3 0x67c44647198cf6 0x95c32f43438686 0xfbc19342578d42)) (q (w 0x258c17d8430864f 0x10c62d38dc31cf6 0xf8a350c4231729 0x331411543e3853e) (w 0x23b436d422b8676 0x32442fb85731b8a 0x117c32c865508c2 0x1cf236dc33b0cfe))) (q (q (w 0x2c5a39ec5050cf6 0x3b41c149138846 0x298c19340ed98f6 0x19941f449158062) (w 0xe44302834c87d3 0x24660b289ee8723 0x298c0048c770205 0x13343f384230176)) (q (w 0x13246e949299a9e 0xcf408a84609257 0x192c22280c5125b 0x13343f389290c82) (w 0x3542062c4231a9e 0x1e0c02b82890baa 0xc432084450186 0x320c19a88c3020a)))))) (q (q (q (q (q (w 0x244c23383ef0e86 0x2e0c51f40318846 0x33844608903020a 0x250c3208303103e) (w 0x267c3e040578846 0x15c461837701da 0x2564460881f01aa 0x1f9c2118ce10606)) (q (w 0xc4062839080af 0x1c2202bc0570063 0x2454061836b00a2 0x15c3ee8b7f0676) (w 0xc0c4ac89430c82 0xc6211803107f6 0x14619e8bd71899 0x3634074800d05d1))) (q (q (w 0x3a4006838280af 0x250c32080511b1a 0x108c1fd830312b2 0x119c54a801a80a3) (w 0x45c52f40c3867a 0xb9c6268a1b07d2 0x108c05d80570e12 0x3634028852b107e)) (q (w 0xc6018800d01d2 0x110417381150185 0x3a400680310c82 0xc602884231b1a) (w 0xc2c02bc00d05cd 0x111432080bb0886 0x2ee02884230062 0x133400480c90901)))) (q (q (q (w 0x190c64180bb003e 0x14401884450c82 0x1a2c6cc40098846 0x1a7c26b86d08063) (w 0x33546d940518cfa 0x2ee004838d1b6a 0x132a062c19f0a15 0x9d2076c72d0eda)) (q (w 0x2de4354411782b2 0x454091415985ea 0x39c1c1428980de 0xa946ff430b81e2) (w 0x248a1c8c47f1c4e 0x12bc3a943e98cc2 0xfee27684e907b2 0xa6415486bf112d))) (q (q (w 0x142e14088948997 0x18a2321cb7b1b91 0x30120fcca2703f2 0x12443fa82a9124a) (w 0x1db610989b68da3 0x26aa38dc71b1019 0x176c1b583391212 0xce61848091001a)) (q (w 0x26723eeccb50f5d 0x172406a87e79062 0x4cc4d581ff1e8e 0x19bc7a6833904fe) (w 0x24421286590612 0x20fe1dd80148673 0x20043d782b30931 0x26ac7a380d5101e))))) (q (q (q (q (w 0x3419c81530612 0x9fa0a9c091084a 0x24ec1b683a30776 0x1964184866f0afa) (w 0x24400685db084a 0x273c41f42b38672 0x2e32c836d0016 0x2c2bd84230e35)) (q (w 0xce42ed830902a6 0xacc0488425001a 0x9fa005ccf70266 0x8da048c427084a) (w 0x1412680eb1bd6 0x278424284950d16 0x54e2b2873c8267 0x1ebc0b987dd101d))) (q (q (w 0x137c09d82379002 0xace06283b284ff 0xce6750800b187d 0x1c3a1d9ca6d0565) (w 0xecc40886e714a6 0xacc15787b31002 0xa0c41442af8f5e 0xc643c744258d02)) (q (w 0x1ffc0978748890b 0x13544734495884a 0x1ffc1598495062a 0x381218ac3f7084a) (w 0x4bc1fbc7af052e 0xc543c784250ffe 0x60c02e8822892b 0x14140af82830cf6)))) (q (q (q (w 0x200c03288051462 0x1fec2d38a8b1b3e 0x13d41e683270c2e 0x3bec7a3817905de) (w 0x204426a8ad51016 0xc543c7849514da 0x1ffc15986810fa2 0x239a02ec38b084a)) (q (w 0x10943ff82b315aa 0x30bc27783688307 0x152c3408183188a 0xc242fa405d80ba) (w 0x3bc6228c2f09de 0x10943ff812f0d02 0xecc3ff40ef8a96 0x1d9c41a4183884a))) (q (q (w 0x110c40f80d50f62 0x14e4177802900ce 0xce4192835506b2 0x2443c7859f100a) (w 0xf34200840d1b06 0x59402e87f7100e 0x60c40886e70e1e 0xa621287ff0566)) (q (w 0x13cc2548179055d 0x10943ff87fb0052 0x60c40886e70e1e 0x256407a88168053) (w 0xa436c84cf1b06 0xa602e81831022 0x200c2228c230ce5 0x110c4d5809105de))))))))) (q (q (q (q (q (q (q (q (w 0x202c077879112b2 0x1ffc159805d0052 0x9c6b84067884a 0xbbc1aa835b063e) (w 0x100c33780910882 0x169c128878f1006 0x99423e84a1091a 0x10c5178e6d04d2)) (q (w 0x3d44b780fb0f5e 0x1fdc40380d50f62 0x19bc4014251879a 0x24448884451846) (w 0x110c17783a1069a 0x3bc02e880b04a2 0x19c3fd82b30052 0x1462033c4250ffe))) (q (q (w 0xe9c40181570532 0x1bc4267834d1de6 0x3d1c0bc84fd09ea 0x174097868101ea) (w 0xacc01480ef1016 0x1e1c03384250ffe 0xa621287ff0566 0x13c4400405d9e86)) (q (w 0x1ffc41482a90052 0x201c03a406780ba 0x339c3ff40918fee 0x3be033880f00ba) (w 0x2002128c0751021 0x12bc76f42698122 0x68c40589af0972 0x201c7a281831022)))) (q (q (q (w 0x203c02e87ff0fee 0x20040b987fb00ce 0xa607787af0052 0xcf447484d70079) (w 0x337c33587d10d1e 0xa4033880f01df 0xa602e87ff0846 0xa601481831021)) (q (w 0x32b202ec9731015 0xa4406842312de 0x3be21180ee80cf 0x20040778c371021) (w 0x20144fd80091016 0xa4406867900a6 0x14c02e880481df 0x19e40338cc10952))) (q (q (w 0x176014880d0846 0x137c26d81151949 0x108c33c80671982 0x2034374878d0d8a) (w 0x60e02e80ef0052 0x60c400811f0fa9 0x174374878d088a 0xa440684230cca)) (q (w 0x10e42c5405d81de 0x68c12d84a309b2 0x3304077805d1022 0x19e4211805300ce) (w 0x13da02ec029101a 0x134c37281890236 0x17429688011022 0x1aa033c029101a))))) (q (q (q (q (w 0x2e0c014880d0fa2 0x176033805d101e 0x13ca033c6e51021 0x1d4c74b406b864e) (w 0x47e33a865a81df 0x203402e8d850ffd 0xa6c77340298052 0x184c0fb82d280bb)) (q (w 0x1ba43804183846a 0xa6452987d48313 0x200437681371dde 0x31440787ff0122) (w 0x24601487fd11ca 0x20020d1c9731016 0x203a157c23f0a5a 0x68c40881d51b16))) (q (q (w 0x1b3a159c0290ffa 0xc263e8861f0476 0x44c2818b6d0fe1 0x1e3c75f8309022a) (w 0x1fec24883e7101e 0x5bc4d784e909d6 0x68c60987af1022 0xacc13787ff1016)) (q (w 0x9be01487fd0a56 0x136426b85c91b05 0x14b408f8d05120e 0x1f44137880d0cc6) (w 0x9be0d188110052 0x1b8433e84d3044d 0x1f4468286690567 0xdf46c143098052)))) (q (q (q (w 0x6142798a0719b2 0x8fe269867d047e 0x1e3a18ac4d3199d 0xc2418a83f70986) (w 0x96c0518d82862b 0x134c33e8ec502fa 0x1e3c0be813d063f 0x134c40787af08fa)) (q (w 0xddc00c845e827b 0x13d42c78f510cb2 0x134c33e8179019e 0x258c73d8bf68033) (w 0x202c00c813c819f 0xc2418a86e50dce 0x68c408826f1002 0x5ac32140198a56))) (q (q (w 0x202c3fb832708d6 0x23ec01c88b8864b 0x1b0c62385030cb2 0x96c2088ecb1302) (w 0x16942d785ad064a 0x3bec1e689310c2e 0x5e418f84f50f1e 0x310c09e80190aea)) (q (w 0x1b94373880d1016 0xc24407852b062a 0x68c40884d30cfa 0xc7a00cc26f1002) (w 0x1e3c6a987af0796 0x134c00c86710756 0x203c29580290ffa 0x204413788010612)))))) (q (q (q (q (q (w 0x19dc40640198346 0xc7e01487fd006a 0x1b9474888e30ff5 0x105c01a880d0cea) (w 0x9bc40080190ffe 0xa43fe81a31022 0x68e37684f88033 0x167c373884b1b05)) (q (w 0x1ffc20585610bd6 0x203401487fd006a 0x362c3fe426f80a6 0x9bc40788010052) (w 0x2014048881103aa 0xf8421040918032 0x240c0d08e1c864b 0xd5417787490efe))) (q (q (w 0x302411d831d020a 0x115c27a80731ab2 0x1f44472881109a6 0x5f43a3875f0d4a) (w 0x24440583251002 0x1fec00c880500a6 0x13d2039c0290ffa 0x1cc40883cd09a6)) (q (w 0xc94400817d11ca 0x1d7c3fe87fb1016 0x201402980910e8e 0x202c24280290032) (w 0x7b44e040738122 0x2446db880a864b 0x1ce439643398ff6 0x1f642a487270682)))) (q (q (q (w 0x17542ee81a5035e 0x36c4082804b0d22 0x23fc46986cb0d9a 0xce440083091022) (w 0x19fc28287f7100e 0x24440587470ebe 0x6440280530052 0x395a039c073101e)) (q (w 0x9fc368840f009a 0x31420b80351002 0x14c40687ff1a0a 0x2f32026c0290ffa) (w 0x353c08683270a4e 0xcec33f85650a0a 0x19fc00b8bcc8123 0xcc1728412802f))) (q (q (w 0xdb47a483bf10a2 0x149a086c30d17a6 0x43428181b51e12 0x19fc2b28505002e) (w 0x5e048833b16d2 0x20140398565009a 0x54c5e1410d8032 0x200408680751022)) (q (w 0x1594026833b0122 0x201c00c880500e6 0x10a422f40198fee 0x5c19d867f0952) (w 0x251c40840178032 0x16944ef8c04809b 0x35a4276861105a2 0x17ac405874707c2))))) (q (q (q (q (w 0x14143688671009a 0x203c24880530ff6 0x1362ea80290ffa 0x27843568b8b1021) (w 0x202c3a38a0c80e7 0x169428f803b05de 0x87c368867100e6 0x14fc2a0831d1d4e)) (q (w 0x141400c84a9009a 0x14c00b87fb0cfe 0xa43fe880f0922 0x13625d80188077) (w 0x169478686b50575 0x202c3a383e10c22 0x20442f585f9044e 0x12a43e885d5009a))) (q (q (w 0x1fec33f85050032 0x19a426f8053002e 0x87c75340738076 0x12a440881d50e32) (w 0x14142a080530032 0x137c01d80730976 0x360a01dc67f0032 0x19fc28285c90b6a)) (q (w 0x17441ee845680e7 0x1f4440883090e92 0x203a048c0190952 0x75c048807300be) (w 0x20043fb8807036e 0x1ff400b87fb034a 0xec029880d0052 0x14fc1a085411b2a)))) (q (q (q (w 0x251a039c67f0a0a 0x6dc10484c91242 0x360c4f0846b0936 0x9bc2df880f1022) (w 0x169403986050b7a 0x14ac00c87f7100e 0xec40080290ffa 0x150429f83411b2a)) (q (w 0x2ca039c67f0a0a 0xd541ab83e500ca 0x85c110880b0e8e 0x14c3fd81b70ee2) (w 0x14fc18e85411b2a 0xbbc23b803f1dc2 0x5c039851f0a42 0x19fc282853f0052))) (q (q (w 0xfc4db8670807f 0x19fc2828541034a 0xfc2ea8946807f 0xa0c3384065901e) (w 0x1482048c05300e7 0x115c07881fd006e 0x1f4440885eb02f2 0x200428280190952)) (q (w 0x1a94048803f0076 0xa43fe8d530f5e 0x18040eb825c806f 0x13dc1df8f510c3a) (w 0xdc362817909ea 0x12a43528d530f5e 0xa43fe85050032 0x24401f803b1002))))))) (q (q (q (q (q (q (w 0x2ce4278136806f 0x75c30885a51085 0x28c27a8601079a 0x1d1c647878f02fa) (w 0x203c18480b31016 0x141400c84a9006e 0x200402980170ff6 0x24401f85d50076)) (q (w 0x1d943ec8360806f 0xf1c1a38d51020a 0x19fc28287d1088e 0x12a418488110baa) (w 0xec40080170032 0x1960328037007e 0x149427a82ef1d09 0x1e3c18e81a102fa))) (q (q (w 0x1d1c647844708ae 0x19440885eb1016 0xfc2ea8091006e 0x12a43e8803b1002) (w 0x1fec33f85050032 0x125a01bc053002e 0x20043d78afb0972 0x201c0b2817d02ee)) (q (w 0xee01487fd0fee 0xa643d787f108ad 0x1f4427682d50926 0x6401487fd0952) (w 0xdc2b0880b07c2 0xfe0b780170ff6 0x95c098826b0fe1 0x10a434f84810cbe)))) (q (q (q (w 0x15d422b84f51ab2 0x1f4401d803f1002 0x19fc28280190952 0x204401b85611016) (w 0xdc2b0880b090a 0x14c03980530506 0xae46fc82d88077 0x12bc25c816f09e2)) (q (w 0x11c3038358807f 0x35c4fa8dff10ae 0x1c4c1b0845680cb 0xc741a08065101e) (w 0x92c12981a50a92 0x385c2ea83b90ce2 0x240c47e827504f2 0x1f4440381051aa2))) (q (q (w 0x14ac00c84a90fee 0x1584405867f0a0a 0x5c3fd80370a96 0x19601d80290ffa) (w 0xd1c1a083610ec9 0x92c0d287130a92 0x240c13a82790baa 0x6425487d11aa2)) (q (w 0x19400b867f0a0a 0x195a039c6690076 0xb0c07986bf0a36 0x12b425b84970f5e) (w 0x1fdc40388010dea 0x246362880b0032 0x23e43ec834106c1 0x12a43e8809108c2))))) (q (q (q (q (w 0x14c33f85050032 0x19401d80370ac2 0x169434486c080cb 0xe4414c8e331c2e) (w 0x24633485071c4e 0xbc43bc85bb1c65 0x10ec392829b1bfe 0x106c71c899d1dd6)) (q (w 0x12c0488003017a 0x1cc03289b7049a 0x141c3fb8807101e 0x152c2b0880b0a56) (w 0x1ff400b87fb006e 0x201c02f803b0052 0x1ff400b87fb0fee 0x14c406803b0052))) (q (q (w 0x5e3a5860a8007 0xf341f28c150f1d 0xde2eb81f11262 0xd54012841b0025) (w 0xf6c21f843706b6 0x1cd45128a8905e2 0x201c6ce80370e5e 0x1ff42aa84a90fee)) (q (w 0x2a044b140138052 0x201c009861107b6 0x20042eb85550fee 0x141c00c84bb0982) (w 0x13240018805101a 0x14d41a540138032 0x13ca01bc6790cce 0xe4c37583751d1e)))) (q (q (q (w 0x13046ce8963101e 0x1854308878f03e2 0x12a43fb8807191e 0xf3460a403b9002) (w 0x1324647803b0f1e 0x12a425d88010026 0x20142eb85550032 0x383440240138006)) (q (w 0x177c6a288a08077 0x2c04719405f8bae 0x15543fb83db128e 0x13040e888050bae) (w 0xc01d80130992 0x4c02f85070032 0xc40285550076 0x1b241de880e8027))) (q (q (w 0x178c009880b128e 0x200201dc003100a 0xaba01dc03b009a 0xf641aa40658312) (w 0x8cc16c407385e2 0x78416a409182ea 0x4d431e87ac8167 0xdf4765410d81be)) (q (w 0x1a6c32a845f09e6 0x20043768e4d1236 0x6425485bd009a 0xc009880b069e) (w 0x4c60bc8296809b 0x106c1ad83291bd9 0x10fc21b8b890732 0x155c4f08da50b6e)))))) (q (q (q (q (q (w 0x11b453486c882a7 0x1cbc3bc81530936 0x1a2c14f82ad07c6 0x62634585e682a7) (w 0x2e6473e83b9171d 0x43c487849b0312 0x13440781531b9a 0x202c032880d0076)) (q (w 0x1ff43fb88070026 0x201400c85070052 0x5e427a40138006 0x124440084a9080e) (w 0xa43fe849f0f5e 0xec5ec880a8077 0x201400987fb0032 0x13241bf403b8006))) (q (q (w 0x2d8c3c7404d8982 0x101c2ea89010c56 0x12a425d8801128e 0x2f644058577052e) (w 0xec35889e10b4a 0x1fec00c86a50d16 0xee00188050026 0x1c14319874b01b9)) (q (w 0x31e20a9cb8f0d92 0x3ad471941898dda 0x175c0c1815300be 0x132440081891016) (w 0xec40784bb0982 0x12a428387f7100e 0xc402844d0032 0xb5201dc0130ff6)))) (q (q (q (w 0x101c27a81650262 0x12a425d88010312 0xec0018c430032 0x1a3201dc0130ff6) (w 0x202c001880517b2 0x4c3fd8e9100ca 0x4e01d880d0cf2 0x47c2bd852d0be1)) (q (w 0x204400c84a90fa2 0xdc47a888e88077 0x191c292803306da 0xce18684290cb2) (w 0x1e3c77d89b31001 0x17e4058f49064e 0x1962e481ff06c1 0x19437b83dd0279))) (q (q (w 0x196419a88e919b2 0x15dc02f880b061a 0x191c01d87d10066 0x204433e86550852) (w 0x6425480030026 0xcc2bb805f198a 0xce21487d1061a 0x10ac019892d05d5)) (q (w 0xce00c84a90fa2 0x12040a58ae504e1 0x1040458d830d3e 0x6425486710342) (w 0x2c5c0788903061a 0x44c281807b020a 0x12a433e8cc1121a 0xcc00988110032))))) (q (q (q (q (w 0xa6412582708077 0x68407b82d504ea 0x1ebc0b38ab10ce2 0x330408985030076) (w 0xcc48681050cfa 0x6425480131022 0xe543028b988067 0x38ac087858f03ea)) (q (w 0xaa43688e1f057e 0x124428387f7100e 0xa43fe852d101e 0x5bc423403b8ff6) (w 0x1fdc40384af0083 0xa43fe880f0922 0xca40128d3480bf 0x5441ad843f0836))) (q (q (w 0xbc41ca83d900e6 0xf8439d40658922 0xec032805f00f7 0x14b4248880d0aae) (w 0xc4028019101e 0xa43fe80330ff6 0x75403d880a8077 0x2044019803b0ff6)) (q (w 0x14c405b405f8026 0x9d413981070216 0x2cc01f82b7050e 0x34746a3874105aa) (w 0x120c271848f0926 0x202c55383e100be 0x201c01d86a503aa 0x201400c85070fee)))) (q (q (q (w 0x1fec00988110006 0x12e401487fd0066 0x1b9c2c7403b8032 0x1694338851f062a) (w 0x203c35886ad0552 0x204401d88010612 0xcc00186810026 0x202c2c78b22807f)) (q (w 0x4c40883150dce 0x1a041d8803b1002 0xed41dc853309fe 0x155c00c8e0105de) (w 0xcc3fd8003100a 0x17c4f4867080bf 0x13fc177803f086a 0x14cc700863b0c66))) (q (q (w 0x1fec00188050aae 0x2004184880f0066 0x1ff400988110076 0x641da83b90052) (w 0xc372823e80bf 0xec40080131022 0xec18a880080cb 0x2bfa045c0131022)) (q (w 0x18fc05f8d350aea 0xfc29184ff0342 0x249417782f70b4a 0x11d462f8ba51b86) (w 0x4ec076841908da 0x202c2c7813d01ae 0x203402f808b0dce 0x2004184880f00ca)))))))) (q (q (q (q (q (w 0x204401987fb0076 0x201c22680030026 0x6401487fd0fee 0x6401a85a28007) (w 0xa43fe80030ffe 0xce18f87fa8027 0x1ffc33a86e51d22 0x4c406852d1002)) (q (w 0x4e01480031a0a 0x1ffc00984c71021 0xda001c0190006 0x251a009c0530716) (w 0x69c4db40198bc6 0x26dc0258902806f 0x12bc25c80408077 0x1061c38570807f))) (q (q (w 0xaac14e8b1f07bd 0x201c644849705b2 0x1bec25b84870fee 0x12e0b980290ffa) (w 0x13d420383191015 0x446c184cd098a 0x1c441a781130a06 0x203a008cc4702f2)) (q (w 0x1bbc375880b17b2 0x774018405f900a 0x2d9440586ed101e 0x17c4068ea11636) (w 0x12a42668d830726 0x1fdc18e836309ea 0x200c28086830e22 0x202a018c8050006)))) (q (q (q (w 0x239440789731092 0x204401884610952 0x140c3e78575100a 0x311c00884890246) (w 0x1bb461c401182f2 0xa6446988248063 0x24fc40786470d82 0xc4405858905be)) (q (w 0x12a41c9836b074a 0x2044630854b0d0a 0x2be406180d501e6 0x253454a8bcb08c2) (w 0xcf408a806f0512 0x1a0c008800f0086 0x1ff43fb880702f2 0x3e00188030052))) (q (q (w 0x387c61d401184d2 0x12445df8ae91792 0x360a018c16f0b4e 0x1e3c22b86db00ee) (w 0x1f4427485c10952 0x10e19d8c091016 0x17e07882830751 0x17c281877f0511)) (q (w 0x444088031101e 0x1fdc403880b185e 0x200440680031006 0x1f3c01487fd001e) (w 0x2c3c1fe818680cb 0x22ec5b584d90cb2 0x15ac19d8b811812 0x201c032825100df))))) (q (q (q (q (w 0x19600788010fee 0xa44658c1b1795 0xc440740778006 0x202c14180f30752) (w 0x3a8440187f7100e 0x3c400800300ca 0x204440680290ffa 0xfc6c540318022)) (q (w 0xea440784910a8e 0x200c3fb880701e6 0xc0328ea1100a 0xa43fe800f1002) (w 0x18140088811101a 0x38b4602403f8062 0x19624882a91c3e 0x135c67189910a05))) (q (q (w 0x1b4c162408b8cfa 0x2de1fe85c312f6 0x32c02f808b1b06 0x19440786df0d32) (w 0x204433e8031007e 0xa43fe87d10022 0x3c40080031006 0x2be434286bc8023)) (q (w 0x3c419e811500ee 0x342c3248157188e 0x1fa433086790006 0x3c40080110a5a) (w 0x1a9434686be8063 0x4429680310c92 0xb4a008c00f1002 0x30dc40883e90532)))) (q (q (q (w 0x20143f4880b1df6 0x202a018c0530a5a 0x1d2c537403f9d02 0x12a4407872d065a) (w 0x13b42758491091e 0x2d5c22687f7100e 0x200c28080290ffa 0x17a406e405f8006)) (q (w 0x1cb43a5877b00ef 0x2d5c02f8b4f0117 0x3a84280822f15f6 0xfc302806f100a) (w 0xc440680751022 0x440b281770f1e 0xa43fe87f7100e 0xd3c22680031006))) (w 0x7c00f1002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1876136),(2,67),(4,123709488275657),(5,15369674953),(6,163),(7,118210990243997),(9,1121520016971981000),(10,119860593524869),(11,970576426634571260469858345028),(12,69827377815599),(13,119860593524871),(14,1099005867796832419),(15,119860593524883),(16,702641815212294172),(20,1745064),(25,123708481273943),(26,123703179010133),(27,3557154823),(29,434183),(30,626464763342024317485643481222),(32,8052379083746471807875246555832326),(33,5172608729973432028650921192554528),(37,6198678019250835750941),(38,15053115179580162408514),(40,1153061708313092311),(41,2040039),(42,1139537164662710374),(43,108311694327940),(44,13825794191),(46,3959857172),(48,1148550411634647175),(50,563005485268770869),(51,1157562008532746366),(53,9445813953359817425097),(55,9408924972110090674344),(57,3837359663229853835334),(58,69826102698050),(59,498227553768943085896983434676336578854958),(61,62128917282889),(65,1148557009375502561),(69,11510574380008983823503909100508700963726963523630),(71,8892375602350102446216),(72,6509928465),(73,8523620444),(74,9335137996365948010692),(76,4058752127208774164559),(81,1013428127551193233),(82,1148541614736162970),(84,364824557313466377),(85,1153061709319774427),(86,9408852910117939150934),(89,368672),(90,628946084324630586615332479116),(91,42540468506039465927891830389152694429),(93,9335137992516717682876),(96,2150170652589545835751205056823317),(98,8322211925),(99,3984965149812410785837),(101,1148557009375387855),(103,20771337580030681127386425495774412844),(104,7583793169),(105,7748474768760792842387),(108,6980034645),(110,807170154911494033511581073480),(114,3099179117818564100100),(117,69827377405997),(119,279806488733480985624857452576),(121,10537312308),(125,14295408692),(126,123154966773793),(128,117108525670452),(129,7859258840734296490036),(132,3837386691974577856580),(134,77380587593330974196670493),(139,3355713563),(142,8560302679977648242821),(143,9408979025203170099362),(146,1031448024156020871),(147,69823015378970),(149,491537),(151,139102516093015),(153,38388006945229944470118453),(154,46732801359901),(155,1139543212245655740),(156,69822882408029478682918998),(159,69827377405981),(160,6241361941),(161,1139543211977195725),(162,1153061707440644304),(163,16711860310),(164,69827377619015),(167,76168673036345256067563573),(168,8389402653),(169,21103725760616665366321801554655821868),(172,37782769240634789804351524),(175,1013427024684040328),(176,9150305718973622263861),(177,1040453574143393942),(180,7932775561465785286759),(182,1139536064412590180),(191,247607957346947703477347958790),(192,15089819494550180372486),(194,77380661402831324217827543),(195,70126220901799928511668391),(197,309517654655852341339720425522),(201,1315079681447600132),(202,1315106069726666756),(203,1148557008301646014),(205,125905424130100),(207,16979255381),(209,9335137992517187403936),(212,69825900986415),(213,1315079681447600149),(220,77078356160943124741931170),(221,1080990367828877417),(222,1139542661550219398),(228,127008023134343),(234,140204713058533),(236,72846562295392469364818062),(237,138552828133500),(239,122060220710965),(241,76473450434668909953187892),(242,2292174754193703449684779915591684),(243,441403896880578610),(244,102266259734690),(247,572014334193319983),(249,1080932088410931287),(252,42540468506038256817591281268511187106),(253,9445818464106941382829),(254,76171182140318101745598517),(256,9150490372056036835381),(257,1085469776657268881),(259,486445391383535689),(262,631415616657173125778357067908),(264,33853944789817235360546820),(266,37783064370525570580578357),(268,9408942992007232037030),(269,62871743399174749788635270),(270,7383104138712711135512219638857748),(273,628947897750361596845895565510),(274,14647097636781151256582),(275,77380661434359821083852962),(277,8855477605105967636676),(279,385041),(283,138553498861724),(284,14610325736477352624144),(285,140202431144086),(290,633902378212016725990781411528),(292,69827377635407),(298,1080950232232018052),(300,74357940935334443680751763),(301,9408947489558740263112),(307,3911092578734896873490),(310,46733808017437),(317,1384500),(318,80273342496881),(322,67103426737414140121596054),(327,9371959417022582866041),(330,5704687645),(331,138549740666941),(337,8301998720048258031644),(344,68010121097625910757654649),(345,9408979022453115904162),(346,8486515701484524347494),(348,436895898267099168),(351,68725651431484),(352,9445872508947844579380),(353,139100905775156),(354,1139514621251829917),(355,14362280022),(356,1135011022429847605),(358,2080959),(359,631425288912419899384035377314),(363,1382798666091332498693438533555644461717463106),(366,80273342496835),(368,122106193763037307189280812),(371,887298196832829572),(372,896305396087570564),(373,950348591616016516),(374,124804368744580),(377,31435797993689342836023328),(380,1139537163924217958),(382,454910295165534213),(383,32946918257610494450909188),(384,1148557009375371469),(389,923326994590113926),(392,981901830580764805),(393,1031444175261311109),(395,1008924524165496928),(396,925713),(397,77379554454049721255460998),(400,1139533865389334624),(402,32988906004525),(403,1080987620258488521),(405,76472491149923984379772981),(406,9408979020804720935127),(407,53331616145440),(408,1040457422434017446),(409,12027736550504854511622),(417,9335088446873300566118),(418,1148557009174143191),(420,77077913371533560258347208),(422,131956026753228),(425,5192923331761572799416064630440020),(430,1148557008301645984),(431,70126220915305778919956615),(434,11275272294),(435,9298240003512342618217),(444,1368114),(445,12839492374438441771036),(447,15053020595190753755202),(449,923326993851793540),(451,14647097636781151133702),(452,932334193106534532),(454,1139543212715417788),(455,986377388634980484),(456,17614339997537664875038459615519064070),(459,468425493705203782),(461,172881721430971722681350956225606820675628),(462,9445746393864224350353),(468,77078356079842593428635700),(469,8389042193),(480,1148557009375502524),(484,16040190086),(494,123708816728197),(501,2271892346101135253292025345753104),(505,1139528367697264668),(509,1002763471934460534692644405280),(514,72845344589573134576918664),(517,1085494519158989007),(519,563003285574426692),(526,37783101282028116576337973),(527,14610325736477352624161),(534,53332153114644),(536,170159960956102633712153737105174216163372),(545,14295793812),(547,74357498236003469619675304),(548,16845365342),(549,1153060608667197588),(551,4685981958661636546583),(552,46733271146501),(553,8560329703775375245365),(554,572024229395669073),(555,8855477608954727776388),(556,76171218979794942963597436),(557,8412670146501176369202),(558,77380661434359820211380431),(560,122060220711062),(563,1013428127551529110),(564,262474118187642284387105824774),(569,1040449725516660871),(571,116561655931021),(572,69825297244207),(575,3689646084756466712582),(578,11275468913),(580,905311496569012357),(595,2515281262251981731506388558430236),(597,77380144848953015792959657),(600,1153060609002676256),(602,6510313559),(606,345767763420896643920314199892274473918470),(607,557140121105158536195325837472),(613,9445795932904865898549),(626,436900847076106313),(632,794684),(645,117659086553174),(646,134155117174932),(648,468430992672440327),(650,572019281391919153),(652,64380760693736904388812860),(654,77380661375801475418267793),(657,1062977070777794724),(660,1823994134176776196),(662,138555176583265),(666,1108009218089869447),(667,38387896246746154290192452),(669,77077913371531361771659426),(670,140204712927451),(673,1071984270166769830),(689,134155654045844),(692,70126146709430937800056852),(695,37783101295547712356712501),(698,140202833797267),(703,544994935452770372),(710,2211045120614873819911350741155844),(713,2515281263158786803703400460992540),(714,68727664894005),(716,7181320245),(718,69825498677328),(719,1148550411634614491),(720,68727664844845),(732,13429788193594314162220),(739,10773348945742319231020),(742,9408924972110761762992),(743,4026916903),(744,1135039063399170220),(745,77078319244940828349309135),(748,77078356133924276428005582),(754,1139547611433074913),(755,8389607469),(762,1044949476249731207),(765,1153060609002676321),(767,4612194982366664106037),(768,1144046262788145326),(769,963863238788849750),(773,807168341448901064183173947460),(774,32644834507272615811907604),(775,3355615251),(780,9335178535360469524668),(781,64987179291709346206105745),(783,67103315993876210384027793),(784,572010485164662857),(785,1148554809278275744),(786,8389042224),(795,954873083440439365),(804,1548385),(806,9372080965826292457557),(808,609138438975003871660595593416),(814,4612194980717128228937),(822,16980549684),(824,16443547700),(825,16443416628),(838,141303955652732),(843,1148557009039925461),(848,1031444175865422030),(849,954848891298807869),(852,3837377681477190885412),(855,117111747322013),(859,609136020496080754006671147156),(863,140754468831420),(865,1148536116574019782),(872,8560320643241886785589),(873,633902378359595188228338614447),(874,16913473660),(875,1153061708313116862),(876,1148550411231936713),(877,9408879931166014693577),(889,114907488723036),(892,1751936540138848260),(894,1769950938648330244),(895,1787965337157812228),(897,1751958533056086060),(899,1842008532686258180),(900,131951194325124),(905,76473634987712128990503090),(906,3252501),(907,3318037),(911,3219749),(912,3252517),(914,3350821),(916,30830043577577798159613956),(917,14352044320389790793794),(918,14499618272979467206722),(919,1783483730447679532),(920,8389042212),(921,8892402627247341117606),(922,1842030525603495980),(923,2271773491464582780496249394085892),(927,76168525444361773663297565),(929,1040455223410835663),(930,76170222797034074375888946),(932,16912810140),(934,3252551),(935,3318087),(937,14942340130748496445506),(938,3318109),(939,14610298737421724516418),(940,80273342496875),(941,1026900988382969956),(942,1144046262788145295),(945,954843394345042004),(948,1134987379439861884),(950,7449518127),(951,1143994578694602878),(958,963850593599782998),(961,1035908187637710950),(962,1008886589873487968),(964,20605326109423714648438051064108302364),(969,1153060608667017403),(970,54429382639636),(977,1080922741421121609),(986,12013756469),(994,508966138500743185),(999,127008023060627),(1001,954875284611965093),(1002,77380144799409572540645536),(1003,123709018079327),(1004,1108009218089869462),(1005,5132043909859360581162755589120148),(1010,9371905371622259269685),(1011,138548934516756),(1012,1139547611097391305),(1013,1085494518890438791),(1014,139104663568484),(1016,103364630290565),(1017,77077913376038260135559344),(1018,68725651185684),(1020,3837377668281373466660),(1028,468430992873914404),(1033,1139543211977056444),(1034,1148541614467727558),(1036,558512881428783188),(1037,4685936918816468164647),(1038,1040449725718405255),(1039,117112082825268),(1040,118211795779636),(1043,138551150108725),(1044,14430150708),(1045,1153060607525888052),(1046,103915594154037),(1048,138548934582325),(1052,1117012568181407864),(1054,1085493419378811013),(1056,712754),(1058,1035953272043544681),(1060,1139543211977023648),(1062,720662262109577349),(1064,1085487370991116421),(1066,1116972980930379896),(1068,3984965149814021595209),(1069,9371981942711529709673),(1070,9445872508401713062036),(1077,860291444220592181),(1087,17046364213),(1096,8560329690577946796126),(1111,8389492795),(1123,508966138500735047),(1127,85770296008733),(1129,69826572435503),(1136,491549),(1137,463922444504809545),(1138,8523849822),(1140,8043748802220925706402),(1141,8523595859),(1142,105014636109975),(1143,468430990793293846),(1144,572025878998433845),(1145,7564052382712138514580),(1146,69827176570983),(1147,1153061708313116883),(1148,8523395679379461947524),(1152,1013431975439212689),(1153,434198),(1154,712757),(1155,140204713124076),(1157,69822882403525879189782660),(1159,69827377725500),(1161,1148536116775346377),(1163,1148550411634647238),(1164,10805551157),(1166,495453140528439366),(1167,8892375591354986168456),(1171,1139547611097530583),(1173,2576145827059595894476409508675630),(1177,8892375595753301155976),(1178,125908377247892),(1179,1153054010859135133),(1183,1040449725517078678),(1185,1098995421161300169),(1187,8523849838),(1188,9408924968811555430545),(1189,999917328266346631),(1191,1148557009576796348),(1192,8486529217774857560160),(1194,77078356160945324436471970),(1195,3557064724),(1196,117111747322004),(1197,1153054010859135136),(1198,1153060609002873020),(1199,139104663568468),(1201,262470492037476332793191841836),(1203,1108003719121911891),(1204,7933005284632488460420),(1205,9445872506201817268374),(1208,631425893117043759520488333460),(1209,69826572509278),(1210,139102516822164),(1211,1044947826982305928),(1213,1153060609002676412),(1216,122060220784775),(1219,8523595867),(1220,1139532766213980314),(1222,1148557008301629628),(1225,16040058974),(1227,1040445326731427912),(1228,29140413816852),(1229,3557007380),(1230,4026966036),(1232,119688268305299409180672066),(1233,140752589611215),(1234,1639378441399312433),(1235,69827377725493),(1239,508960090515644448),(1242,794672),(1243,434214),(1244,9445881522749001547998),(1246,563012082606874641),(1248,4026966052),(1250,563007134804353069),(1252,454914145604223049),(1255,9335097462319832735945),(1257,9335097462319832735908),(1261,1153060608063037614),(1262,3984965149814021595204),(1264,69827377856604),(1267,454914145604149268),(1269,8389042196),(1271,8389042208),(1274,68727664943149),(1275,11878760480),(1276,16711483548),(1278,1842030525804879918),(1284,53332488560657),(1285,67623992074260),(1287,77380587638373577205080233),(1288,563000536661000252),(1292,382843355278901268),(1295,4464566976134219612168),(1296,8523595827),(1302,76473450484242044314583200),(1305,4868332964281059952613237246247048),(1306,2039860),(1307,936835043887792261),(1309,4501275802401721557015),(1310,9298194951023394496617),(1313,9298194966416557285481),(1314,1368117),(1316,68727664902197),(1320,9003056068993060470893),(1321,1318972),(1322,9335137992516583399625),(1323,572025877857533981),(1325,9445818464106941358256),(1330,572013783833829449),(1332,314470321470415540720478142508),(1336,1153045213423935648),(1337,9445818456958974943392),(1338,1153054010859167904),(1339,1153045214363574432),(1340,563017031214735420),(1345,8855473099851636269140),(1348,15053034108739421585474),(1355,1148541614467629206),(1358,1148541614467727510),(1359,4686017992406457950253),(1360,69827377668125),(1364,8892371098750475092104),(1368,3557031965),(1370,1153060607123554492),(1373,8892407127547896733865),(1374,9445881522749001416890),(1377,7583563793),(1379,9372026978707803414633),(1380,9371972920119112179817),(1381,1026930674324349033),(1383,1080990362527146085),(1385,1153054010859307215),(1386,140203907621071),(1390,9298185943824139755625),(1391,1024029),(1392,434205),(1393,16040059002),(1397,4169432588350818648072),(1398,1108007568553976006),(1399,382843355748802580),(1400,633902378470275652120437309614),(1402,123314603042287727034376258),(1404,138003139313814),(1405,53332421550112),(1410,87970863448114),(1411,53332421550148),(1412,8523726945),(1413,572010485097603104),(1416,10134478942),(1421,572019281996062790),(1423,8523227183),(1426,508960089911697440),(1432,64383048427813251870597268),(1439,69825296998447),(1440,307042983687519092713074475052),(1441,37480722203630075017445425),(1442,37480832969660160073408558),(1445,8892235975917911220360),(1446,1139534415481462938),(1447,468429892288651341),(1449,468430992873742368),(1450,3837386691975651647561),(1451,3837386691975785865248),(1454,393233),(1455,486445941273698372),(1456,468429892825489444),(1458,8523595835),(1459,1148550411634647206),(1461,9408924972110828986569),(1462,1548320),(1464,4501496501875354517541),(1465,37782953708079925550268453),(1466,4612172464368527114300),(1470,631425591586668718407550746814),(1473,14966317181),(1478,481942341511979081),(1479,8523726907),(1480,1148557009576927420),(1481,1135026966690889852),(1483,70126110207819738898407560),(1486,12064648055249806393410),(1488,981902380337037398),(1489,2576128491365168170659189658861612),(1490,50583642480708),(1491,76473561164678446676459677),(1493,8560329699926614810760),(1494,8892371093253386739848),(1495,9150670547930928717944),(1496,1080990369707925609),(1497,653663775765798617456075390980),(1499,122408425186410819356295234),(1501,140754468757692),(1506,8523620374),(1509,70126110207819738898301060),(1516,69827377897575),(1518,7564011834922329342097),(1521,3837359659931050475552),(1522,1842000837849948164),(1526,1067478469435760772),(1530,68726255427661),(1533,6912622639),(1535,468430992672694351),(1536,896273505820680260),(1538,563003285440069692),(1539,53331683303456),(1540,140202431144134),(1541,88255422209552704338296836),(1543,122608969900183),(1546,123709957996689),(1548,572025879736934494),(1552,1153060609606951141),(1558,1067410293070250052),(1559,1080989266169765993),(1561,508966138500882449),(1563,69826572509281),(1577,134154848739524),(1578,3837377684775725768740),(1586,134154714497157),(1588,74357498236005668240351430),(1589,1139548160517644476),(1595,1237045),(1596,1153054010859307209),(1597,117111478526085),(1599,53332622778385),(1602,9076883578784056991945),(1603,563000534513369133),(1604,6510051357),(1605,6509994013),(1607,508967238012313617),(1608,9408884439714182586569),(1609,87970997764105),(1612,981897982155915292),(1613,3984965150914137202761),(1615,1108007568553951285),(1617,9445881521099398504670),(1618,1108003719927685270),(1619,1148557009375518910),(1620,138003138920575),(1625,1148544913002610895),(1627,8389402677),(1632,1108007568553951367),(1637,9335137996365948010660),(1639,140752589668509),(1645,69827377766487),(1646,81917643235378),(1648,1139528917520589001),(1650,139102516822173),(1651,139102651064477),(1652,9335137996365679403184),(1653,14966317166),(1654,1237042),(1658,3099323249499784232966),(1660,1139548161054703677),(1667,6375833623),(1672,114905475432480),(1674,1450016),(1675,1153054010859307153),(1676,139102651064468),(1677,64383048427797858506407997),(1678,123314344747336099095494722),(1680,1085491218744680517),(1681,454892702778163205),(1685,4058752127208774099017),(1687,1148550411231879313),(1688,1144032512986611838),(1689,463918595878494230),(1691,139652338819167),(1692,1080989268317249641),(1693,7010555477762455486575),(1694,901257829432703996034072281156),(1695,1450044),(1696,9408852905719624155286),(1697,9445818456959444689056),(1698,508963937866604583),(1703,1040455223679312073),(1705,68725181423645),(1707,4464566973385440542788),(1709,9335034403677772824780),(1711,1116979029250982008),(1712,17046528094),(1718,1008926177124515936),(1719,77380587593335931865243849),(1721,6912647215),(1724,4686022496006420889679),(1726,55528894382125),(1729,119860593524904),(1734,14295834757),(1736,9999654948),(1737,7583686688),(1739,1044949476249747601),(1747,9999712309),(1749,393245),(1752,8523595814),(1760,3394583752918373408805),(1762,8781690632659889864870),(1766,69827377856572),(1768,12684795957),(1769,279807395833728110513388732462),(1770,3837386691425090527264),(1772,454910297112125460),(1775,68725584339012),(1783,7583793197),(1789,47834259169287),(1791,32040297616812779986280454),(1792,468426593351049284),(1793,794711),(1794,4026769425),(1800,9003096601389706879145),(1802,1067410293070004260),(1807,68726725247029),(1811,30225580730828577084424198),(1812,1819512527668027438),(1817,572019282331631663),(1818,77380587593330982787858601),(1823,5111761501465224958596606862622853),(1825,20605184107795874617124120365495451668),(1827,74357830281905344559308966),(1828,9150598490336890331256),(1831,74357719601440902302277839),(1832,139102516387987),(1841,9335128966624020021405),(1843,1148557008704381135),(1847,572025879736918069),(1848,1044961022799683717),(1852,21103786620225480697436294949256937516),(1856,7584096273),(1860,34156176262752335741722694),(1861,1157564208629399648),(1866,8855464099249048592480),(1867,1819516378978623520),(1869,139644487000149),(1871,981897982156275784),(1872,1035953269896061033),(1874,1103503969194827933),(1876,1139544861982810300),(1881,1153060609606852813),(1886,1000287592003346619396503273478),(1888,1148557008570163388),(1889,1139543211977023645),(1898,8486204891529061244949),(1902,1026930677478531177),(1905,1026935627428962436),(1911,1153060607929049303),(1914,9224371949235441213587),(1916,9372026963314640625769),(1918,609136323133350497794323972231),(1919,1008923424519667808),(1922,594279229125618077256545206416),(1925,9408884439714182652111),(1926,76473708774696121551028412),(1927,1139543211977121952),(1928,9335079439124156481736),(1929,139652204519508),(1930,1139543212379906212),(1931,633901772974222060490687414333),(1934,12819316903),(1939,74357129229031411410845828),(1942,8892375592454497812616),(1952,6912925769),(1955,14295793821),(1960,9003056068993060839629),(1961,8855473069064907989020),(1962,8855337961076086874140),(1964,9371981927318366920809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506472 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5c1178afb0115 0x3a8428084ed169e 0x1d4408806f100a 0xa43fe87f7100e) (w 0xd3c22680031006 0x1fa429640118c0a 0x46008880d0063 0x2d3c5ff8afb07d5)) (q (w 0x1fdc4038ea109da 0x201428080290ffa 0x204201fc0031006 0x4403a803f00de) (w 0xd3c3fb880702de 0x46018880d0c0a 0x200c617854d06c9 0x10c2018c80b0006))) (q (q (w 0x27d44578e331af2 0x5a01fc5a70d16 0xf843c440178e5a 0x8d442c861700bf) (w 0x1b32037c55b0b56 0x18dc2ee808b9c02 0xc40187fb0ab6 0x11b436340c38052)) (q (w 0x8c46e98691174a 0x35e5c786110c2a 0x163460580db0e0d 0x13fc62a850f004e) (w 0x1d2c3a8853f0e3e 0x175c402860b0cfe 0x12418e80d70baa 0x1fdc403835b06aa)))) (q (q (q (w 0x156c22680290ffa 0x258a06bc0031006 0x12a45b288d3130e 0xf94400878f182a) (w 0x35c1e683e107b6 0x18dc3fb88070186 0xa430286810b22 0xc401800f0ff6)) (q (w 0x1a4423686ca8187 0x30c2d5806f10b2 0x4ec3fb8807007e 0x1fec2ad80290ffa) (w 0xfe0018803001e 0x1be161866d0d81 0x1c347008c7f00d1 0x36c1c386fd0eae))) (q (q (w 0x2f8c16886148187 0xd542c68aef076e 0x2c1c061855b07c2 0x1afa076c5a90ab6) (w 0x1b841a281971cc6 0xd5402480ec81ef 0xbf2076c55b07c2 0x2bac076810f81c2)) (q (w 0x1a6403780f71002 0x201c2d285a7101e 0x1ff431b87f70fa2 0x3c3fd855b0052) (w 0xfc40880031006 0xd5402480c280df 0xf845838aeb091e 0x200426989708187))))) (q (q (q (q (w 0x201c20e880f0186 0xfc40887f70fa2 0x35464d880510b2 0x143c31c8dd90056) (w 0x1ff431b806f0a2e 0x3c3fd855b0052 0x111a061c0031006 0x5e427a83cd1802)) (q (w 0x1814340859109a6 0x201401f88110cfa 0x1ff431b806f1936 0x3c3fd855b0052) (w 0xea207bc0031006 0x30cc407878f02ee 0x30c07b88010cba 0x143c31c8dd901aa))) (q (q (w 0x1ff401f881100de 0x1fec2ad80290c6e 0xfe0018803001e 0x1e3c1ce8bd900cd) (w 0x1fec2f2880f137a 0x162c40286791006 0x3c001860500a6 0x1a32033c03f101a)) (q (w 0x200c01487fd0cba 0x198433c86870006 0x162c03388010a5a 0x181401f880d00a6) (w 0xfe001800f0ff6 0x135c6c185c3120d 0x19845c882bd157a 0x202c371852d0196)))) (q (q (q (w 0x2e42033c67d007e 0xfc405806f8c92 0x26240968abc8187 0x19244bd8d8309ae) (w 0x1b7c06580c30c8e 0x30e33e803f1016 0x1c743958e0109c9 0x1aa4156802b0326)) (q (w 0x1946028bf5087e 0x2c1c061880f0922 0x201c033880d1dba 0xc40186370fee) (w 0xa43fe800f0ff6 0xac1308be480cf 0x1aa4583843f06fe 0x188476e85b10b66))) (q (q (w 0x124440689e1121e 0x1fdc403880f0a5a 0x1fec00188030c6e 0x1be2061c0290ffa) (w 0x1cc38e835b0092 0x106c5a08193169e 0x27240fb80738056 0x2c1c4ee86210d52)) (q (w 0x1c940d5851681ef 0x4c62478d1d1682 0x1a243198c2d0d81 0x31e0fb80c6827b) (w 0x1cac09887730439 0x1a94247813d0a6e 0x19b40638299160e 0x4c407b843e8263)))))) (q (q (q (q (q (w 0x370435440f78d4a 0x2d0431985368263 0x143a0a5c5170a26 0x18d431c85371682) (w 0x123c0a582610876 0x1a9406380f70262 0x115430540c7960e 0x326c287874b0c66)) (q (w 0x3de2478b410e5a 0xc8c2dc83870ee9 0xf3c31983550a1e 0x52e24780f70a6e) (w 0x18845a08b4f0b39 0x1fe40c7814b13ba 0x11343fb880715de 0x1ff40018803160e))) (q (q (w 0x1cc4e4414b8052 0x2c1c4ee8621087e 0x3dc09e853680e7 0x19b458386a500e6) (w 0x14dc22a801680e7 0x2164319848f002f 0x3de5838c9b0a1e 0x5a039c1f500e5)) (q (w 0x20243548b610c66 0xb0c07b80730a26 0x3b7458380c70296 0x18dc22687f7100e) (w 0x1fec01f80031006 0x30c35280290ffa 0x5e00780671022 0x140401486370a25)))) (q (q (q (w 0x1fec00188030aa2 0x20340298805001e 0x169435f4073802e 0xa43fe82c31936) (w 0x30c01f880b0dd2 0x1fec00188030aa2 0x20340298805001e 0x31e0338811002e)) (q (w 0x2edc5fd8b650e05 0x9342dc87730eee 0x123c1ec859c81ef 0x1ff43fb880701ee) (w 0x14c40286a50052 0x31c0c78c9b1022 0x30c01487fd00e6 0xc4018551007e))) (q (q (w 0x14c402800f0ff6 0x19c4088017101a 0x19e77787d4802f 0x1ce40786ed02f2) (w 0x202c00188030b62 0x30e00b8801007e 0x18e43a881811bb1 0x326c28780490c16)) (q (w 0x30c5a7835506b6 0x1fec22687fd0fee 0x200c014800f0c6e 0x360a061c3730006) (w 0x203c376882b1346 0x200c01487fd17ea 0x200401f880b0006 0x30e0618393002e))))) (q (q (q (q (w 0x200c76e855106c9 0x30c063c7fb0006 0x1bbc3ea40c3801e 0x3c009803f1016) (w 0x20040bc80171002 0x10645a04013802e 0x3de577843b0552 0x106421982bf1681)) (q (w 0x18fc2388b408297 0x97c0a5843716e6 0x3de0fa80f704c2 0x10fc1f686ab0255) (w 0x302c013802b06b6 0xdfc39687250ec2 0x3cc0f1880f1bbe 0x2024084818d01ee))) (q (q (w 0x1404009880d0afe 0x1fec3fe87f7100e 0xc40180290c6e 0x5c400803f1016) (w 0x4e061800f018e 0x9c079c333143d 0x1c943a58c0b0002 0x315420c837f0e5a)) (q (w 0xebc50f414b8c72 0x11c13b418386b6 0x64c38e86f9008a 0x7d40a58183004e) (w 0x18e420d8c550a1e 0x1ff43fb88070c7a 0xa431b87fb089a 0x203406180031006)))) (q (q (q (w 0x31c009880500a6 0x2fc5b94045801e 0x302c391871701c6 0x18dc21b813b0a1e) (w 0x6340f1880f0056 0x376406a80171002 0x1ff406380031006 0x202c00787fb0052)) (q (w 0x183c07140bf807e 0x16840c987230e2e 0x4ec05f863b0c66 0x6340f1880f0056) (w 0x376406a80171002 0x1ff40018803008a 0x202c00787fb0052 0x1c07140bf807e))) (q (q (w 0x268438a874d0666 0x1bb416186be800f 0x29e05380a881c7 0x287c00380010665) (w 0x1d8430583ed014e 0x377c4d0872d0e9a 0x15244768d408003 0x1b9c2f588f70dae)) (q (w 0xc740a4881109a6 0x252440840078cfe 0x355c1e982490f1e 0x203c0ac8001000e) (w 0x145c27f85a501c6 0x376421b80bf0a26 0x1ff43fb8807008a 0x18dc3fd844d0276))))))) (q (q (q (q (q (q (w 0x202c00188030052 0x30c00b8801007e 0x4c4028053101a 0x18fa000c00f018e) (w 0x1424353825f0866 0x2dd43fc8aef1422 0xa431b87fd0552 0x3c06380031006)) (q (w 0xfc40580730002 0x24da000c0171002 0x1ff401a880d0dde 0x1e00087ff0052) (w 0x3e00080330ffd 0x20442638c190189 0x1c40581790c46 0x20340298805001e))) (q (q (w 0x1ff400087ff006a 0x124425a40078052 0x1ffc06280071002 0x601487fd0002) (w 0xd44068d531469 0x1ff4062819f046e 0x1e00087af0052 0x3e2d382970d65)) (q (w 0x4d2009c00113f1 0x1af200bc43d0c7a 0x46c00387ff1952 0xb5455882990cda) (w 0x19c0b280010f5e 0x203a019c0070ffe 0xa43fe80330e7e 0x31e2019c0010f5e)))) (q (q (q (w 0x1ffc019881109a6 0x19b41134033800e 0x284201fc4d30cfa 0xfc4078297093e) (w 0x1ebc3e8881104da 0x18dc00387ff0002 0xa43fe80031006 0x2d14306403f8066)) (q (w 0x127416082090282 0x32a435d40458c0a 0x11442c85a50236 0xb546d58299053a) (w 0x9b4336806702ca 0x31c01f8aa1101e 0x1f4401987fb0c6e 0xa43fe80031006))) (q (q (w 0x1c3ff80010f5e 0x7d40a88b408067 0xf3c1ec86a9160e 0x18dc063885909da) (w 0xc40187f70ff6 0x5cc01487fd0926 0x1ffa01fc0010f5e 0x1ff424980070022)) (q (w 0xfc00087af0052 0x200201fc6050023 0x4630280330022 0x203c14b8a571021) (w 0xa43fe86ed0dce 0x4600880010f5e 0x46008803f1001 0xbbc18e8e8913b9))))) (q (q (q (q (w 0x20142c483711b2e 0xc40180290ffa 0xc400983cd1016 0x2042019c0810022) (w 0x1e3c01980430096 0x13b41f083e70ff6 0xa43fe849302e6 0x1c3ff80010f5e)) (q (w 0xe6a019c0111016 0x2d4c58d85d7076a 0x201c2808973153e 0x202c00380031006) (w 0x4c40680110062 0xa74118892a807f 0x10dc5d289dd11d6 0x8ac17782d51b56))) (q (q (w 0xfc4028d4f064e 0x1ff400188030fee 0x202c00087af0052 0x1ffc0198801069e) (w 0x59c0088031000e 0x203a021c0010f5e 0x40018803001e 0x1aa007c0111016)) (q (w 0x3c022c6e10a7a 0x2004021881109a6 0x4400387ff0066 0x10e2698044801f) (w 0x353c0b8803f1009 0xd3c20483270f1e 0x127c40780431022 0x43d780290ffa)))) (q (q (q (w 0x440198801001e 0x202a01fc0070ffe 0x13d40be8011090a 0xfe01f80331002) (w 0x59c0598e790d99 0xfc2548b6511a6 0x127440780431022 0x201c007848b093e)) (q (w 0x1ebc01487fd0fee 0x202c00387ff0002 0x3e01988010022 0xaca01fc0010e91) (w 0x9b401f866d0fa2 0x43d7800f0c6e 0xa43fe80031006 0x1c3ff80331002))) (q (q (w 0x323c2ee80d6807f 0x202c00387ff07ca 0xc2c888030c6e 0xc4014800f0ff6) (w 0x4c01f88110022 0x35c1db808a808b 0x202c00387ff06aa 0x4401886370b22)) (q (w 0xc401800f0ff6 0x4c01f88110052 0x12a428a8daa8007 0x1e3c00183cd182a) (w 0x200401f8811008a 0x202c00087af0066 0x1ed438940018022 0x133441c4003969a)))))) (q (q (q (q (q (w 0x21a45c688ac800f 0x461df8e4e801f 0x4e13d89050a15 0x3d1c06a89990f75) (w 0xbbc17a88750886 0x31ac32a89748053 0x1eec14c887501ea 0x223c4cc82650b1a)) (q (w 0x161c0e740318b4a 0x109c376822d0c06 0x1a044ba844b05a6 0x5ac4d28bb28067) (w 0x1bf438682d505a6 0x21d40c080db0ef2 0x9cc13081a50066 0x6340c8803101aa))) (q (q (w 0x15fc40481090b4a 0x14ac28085110052 0x9341a786a5000a 0x4c0b6855d04f6) (w 0x11c0278a1e8063 0xcc2e787288067 0x1a450f403f800a 0xdec16c833302d6)) (q (w 0x1d443b5820b0e1a 0x60439486fd0262 0x36c4db8033007e 0x137c0028295021e) (w 0x9342ae80290d4a 0x98470a86c0807f 0xec6ff40458532 0x12e01d8728808f)))) (q (q (q (w 0x14027c2d30416 0x1ae05e890280cf 0x2704035819100cd 0x25d432a89b7008a) (w 0x35401f88750cd6 0xfe126855d0052 0x3d45988f0f0fb5 0xb84147404582f2)) (q (w 0x1b8470087551126 0x132c2c984a50dda 0x106428785a5073e 0x21d46ec843f0c72) (w 0x1eec14c829b008a 0xa401f899904ca 0xd3c35284df000a 0x157413d824d1afa))) (q (q (w 0xc4447801302da 0x413d824d1082 0xa643f827a8027 0xd4a018cf4105f1) (w 0x19a434c80ab1cce 0xfe0cf812f1e26 0x116002824d1c4d 0xc401f86e10051)) (q (w 0x1af2014c0130002 0xc634c8af1105a 0xfe08a894b10dd 0x1042033ccdb0189) (w 0x2039c38b070a 0x384400040818332 0x2045c5050cde 0x12fc23040a78af2))))) (q (q (q (q (w 0x2ae19783fa8153 0x2f6269853b0001 0x2fe443819f1131 0x2061c33b1029) (w 0x283c71a407f80fe 0xf943e240c79842 0x1a6437086b881af 0x5e06f801681c7)) (q (w 0x2e842bf8c8505f1 0x1694325869b05de 0xe345dd86bd156a 0x256c52a816516da) (w 0x19ac445801310c2 0x31c000411b8dda 0x3082063c6ed0236 0x1bb404188990892))) (q (q (w 0x345451640838952 0x20c0d1411b8b7a 0x46c5d080838802 0x46e3768c210d36) (w 0x28b4101816b0f31 0x1a6c34e80831742 0x16f437687e11842 0x5945b640838236)) (q (w 0x2b8c31640838106 0x20e04181368237 0x1ffc1238b5d0f31 0x17b417c4131845a) (w 0x4de2a5854f0c5e 0x18bc0a4c56d0001 0x1bb41fa81310bda 0x5662c180008297)))) (q (q (q (w 0x4dc2d28c9b10c2 0xbe437683f50262 0x222c0a388950296 0xb5c43041678106) (w 0x20b6c501106e 0x18d4348816d0956 0x1a9430281670236 0xfd40988137075a)) (q (w 0x22540a582f90dda 0x46e041888b028e 0x1a4406e82fb1739 0x16943648c9b0afe) (w 0x46c31786310baa 0x4dc0a582f90a02 0x1bb441b888f0262 0x20c4458147112a))) (q (q (w 0x189a06ec3f5075a 0x160c1fa86ed1576 0x1694690850e8237 0x46e041888b0236) (w 0xcdc2f683790a85 0x46c31d850105f2 0x2254041888b0b06 0x2b843dd411b828e)) (q (w 0x4c43041379d86 0x4dc33641478106 0x14f45d085c301c6 0x46c0004137828e) (w 0x4dc73382f90a9e 0x51c16380831116 0x51c52988488237 0xa9c33686bc826f)))))))) (q (q (q (q (q (q (q (w 0x137434d81370532 0x1eec20386ed09e6 0x4de08d81471d86 0x4dc06e80c710e9) (w 0x376163811b1132 0x2036c06d0001 0xe8c1b5411b8366 0x66c0004137874a)) (q (w 0x1524114809e828f 0x242a04fc0631dfa 0x272443941398272 0x243c15f88b7110e) (w 0x44c08a88548297 0x59e0d88000822b 0x22da0b6c40f0189 0x2033c89b00ce))) (q (q (w 0x3d6406c41718502 0x1614000418991ba 0x11343e78138831f 0xb9c1748b4a8273) (w 0x10cc5b941938e12 0x226c2ae88628333 0x68668a8a5a8337 0x23a20d1c9771ad9)) (q (w 0xcf42118ce1007a 0xae01580e4807b 0x22fa072c9030076 0x1e5a0d3c5550abe) (w 0x6ae3cc87a7006a 0x3f20d7c16f0f09 0x13641a640fd82de 0x2bd460341b189ae)))) (q (q (q (w 0x5bc15289fd12c6 0x60475e85c68367 0x34743a989630e4a 0x2bac1aa8049118e) (w 0x18441078483091e 0x1261f08617046a 0x34744b187250b8d 0x2520dac483091e)) (q (w 0x2140c940958af2 0x51637381448327 0x1c220dbc1cf0001 0x160400041cf814e) (w 0x75e195876883a3 0x4bc0eec1711071 0xe3c1c481d70efa 0x207c3b4800d0706))) (q (q (w 0x75e00682eb00ae 0xbb438480950001 0x64c00041e180ae 0xe0c1c78e9f001a) (w 0x78e00681938712 0x157400080950eb5 0x25602b82ed0e12 0x10ea0f0c1e10ed1)) (q (w 0x145c69e82d504c2 0x2f8c3a98b410eee 0x35f417a8b070572 0x1d6c0d781f1849a) (w 0xb743ac827d03c2 0x78c04a81d70ec6 0x1e0a04ac4df0ed2 0x19fc3ad85a5040e))))) (q (q (q (q (w 0x119457c8c2112d6 0x1e143768903020a 0xbac1748709012a 0xe3c0eb8d5b0ec6) (w 0x341c483830ed2 0xe0c1c781dd03c6 0x206204ac00d0712 0x101c19341af818a)) (q (w 0x2b626980ac83af 0x16520eec2f90685 0x5dc42641e18b36 0x61633e818483c7) (w 0x117207fc0ff0621 0x19f412d41f58cf6 0x7fe26c86da83ef 0x115a08fc661023d))) (q (q (w 0x14c5be4203801a 0x85e2ae8858841f 0x3020dcc67d0371 0x4ec46740c185c6) (w 0x8760bd851c8277 0x348a10fc6410489 0x74c2e3422981c2 0x7e636f81f883a7)) (q (w 0x2520c1c55d0305 0x904000422b9706 0x8d61218000845f 0x211bc5670001) (w 0x91c000423f8ae6 0x72e0e580008483 0x211ec23d0001 0x6fc00041cd839a)))) (q (q (q (w 0x2160428000837f 0x203cc0790001 0x70c000407180e2 0x6760ce80008387) (w 0x203ec07d0001 0x71400041c18382 0x71e0e38000838b 0x254000c27b0001)) (q (w 0x19c40a38524812b 0x19f4056845e828f 0x12a40ef4243889a 0x73c0a382e911ca) (w 0x91604a82ed00ae 0x51c33e8c7708c9 0xbac0e782ed00ae 0xe3c79384db05d2))) (q (q (w 0x1e0a123c4df0712 0x19f433f876f0266 0x1d6428f85a5048e 0xbb402b8147012a) (w 0x1b443b14133839e 0x51c04a81330cde 0x4ce1768057039e 0xba412282430edd)) (q (w 0x4cc3c2838305d6 0x51e042836c8267 0x42407b41cf82b2 0x426368875a81ef) (w 0x2547a38adf0041 0x134c3b7402180ae 0x9844f3422b8456 0xbd424886a9180a)))))) (q (q (q (q (q (w 0x64c099875b0aba 0x15740c94133812a 0x34099877d01b2 0x42401087630002) (w 0x4cc3be80d90a96 0x40108763012a 0x8ac0ef4095801a 0xe2404a87850562)) (q (w 0x341748383071e 0x215204ac0210002 0x14fa04ac09502e2 0x1c242f5800d05d2) (w 0x1c240a4876f05da 0x4ce3b7867b0213 0x64e22680290641 0x34720efc4071755))) (q (q (w 0x8ae27684eb096e 0x8d611a823d03d1 0xe043f7828510dd 0x124470f42438716) (w 0x91e0428122848b 0x9260ce830d1c7d 0x92e042815906dd 0x2182003c4d1000d)) (q (w 0x16fc2fa88930abe 0x147c7388f5105d6 0xc3c2208659084e 0xb1c2a5866f003a) (w 0x76187866f18a6 0x19bc28282370a41 0x94e097885e84a3 0x240c082806d02bd)))) (q (q (q (w 0x95e1528dee82bf 0x35b212dcc6909e9 0x19cc08089590a1a 0x31ec1068c088203) (w 0x8344898d6c841b 0x2414080420d8fc6 0x3d44ac820d1112 0x5dc18c879a8203)) (q (w 0x97663b8246841b 0xcec0ff8c090345 0x152c2a98085113a 0x34e09480d28347) (w 0x14341078ea51e39 0x339c0fb84d70d3e 0x155c477420f81ea 0x32cc18e8105113a))) (q (q (w 0x83c6b686c3194a 0x19f42118863034a 0x3f44f78000841f 0xeec1e28317146e) (w 0x19f421186c3194a 0x21dc4448ce7114e 0x19140a4854084bf 0x35b40fb850d0bd6)) (q (w 0x3d433e820f04be 0x18aa107c8771112 0x4240a480d3046a 0x19f436285eb0392) (w 0x97c48c86b684bf 0x110c18b8bed1dc6 0x111407f866f0ce6 0x1f8c1078381070a))))) (q (q (q (q (w 0x229c07a867d0846 0x3fe43b888919ce 0x23a46b684d908c1 0x252107c23b0fc6) (w 0x25dc215807d00e2 0x282c07d407188ca 0x1f628c8a7901aa 0x3ee19f811b0a85)) (q (w 0x97e4ce80d50a31 0x9a611b85051ce1 0x30246b68303103d 0x40a135c9130846) (w 0x108c3f1826b067a 0x9ae12080fc8207 0x9b61828577123d 0x1f8c6b688e91e59))) (q (q (w 0x9c6120840484df 0xb6017802d12ad 0x238a017c0fd05b1 0x207ecd331a0e) (w 0x7e435f4277920a 0x17ac26b8d6d0b86 0x1a6433d87e31946 0x135c6b6427983ea)) (q (w 0x9e60a4827884f7 0x135c55e8ea5044d 0x81c431427d8cfa 0xe1c3ba83fd0b72) (w 0xa64162899d0da6 0xc042e1897b10ee 0x35f413e8d6d0726 0x20ec3de824d0a22)))) (q (q (q (w 0x32c34c86050fc6 0x9e444e85010cfa 0x346213cc8a70642 0xa544ce887701aa) (w 0x89a13fc2a70642 0x1f8c335830104f6 0x9e213dc67d0196 0x9e6453889b04fe)) (q (w 0x7e43de85f30589 0x16f41e0810d014e 0x21dc33e87e304f2 0x436453832104f6) (w 0x7e60ac85eb01f5 0x59e0a481671c8d 0x9e6165828d0d79 0x5400d801f0129))) (q (q (w 0x332c67487d28037 0xa4432982350a3e 0x16f4006895d1842 0x2b4a00fc0a70cd2) (w 0x30b431440a789a2 0x17bc0b3823d09fe 0x88404d423d8292 0x76468b89811b8a)) (q (w 0x1e4a04dc4d10682 0x13cc00a8abd0746 0x7d40cb82031dde 0x116200ac4d30cfa) (w 0x5160fb814515aa 0x76641e81250129 0x1f2c5c981791a85 0x37e44280df15a6))))))) (q (q (q (q (q (q (w 0x17ac3f981fb059d 0x7ee53a801a83eb 0x3ba110ca7314ee 0x5bc19782b915f6) (w 0x172c040852084f7 0x1e404a40818cd2 0x1e8c434407980da 0x9de13b888884ff)) (q (w 0x2bec19789fd06fd 0x9340028bfb09e2 0x9ec45e42818572 0x6ca13dc0050502) (w 0x2c9457d82818536 0x219c43682d517f6 0x9fc126800504f6 0xe5a13dc16f0376))) (q (q (w 0x12bc30884a70a62 0x13b415389fd1512 0x5bc278832f135e 0x9345fd8005136e) (w 0x217c43d888107c2 0x1a940dd827f04f6 0x9ec65b88848507 0x17c1ad427b8506)) (q (w 0x10fc21d80270832 0x14070802d12ae 0x1a545a1835a80bf 0xb4c10382f50306) (w 0x38a403481d31476 0x1c2c38e872f1d2e 0x41c37c86ff0a52 0xc640d6890304ae)))) (q (q (q (w 0x17c5fd8005136e 0x5fa0c1c24d026a 0xaa42ff81d3820e 0x60c0d6890304ae) (w 0x227443188a3136e 0x1413d889f10ee 0x9ee00081bb049a 0x82c14d832f12c5)) (q (w 0x26dc16a80b305b2 0x282423681d5001e 0xa0e15c800518fe 0x5dc142c4050035) (w 0x1e7413e824100fe 0x181400781f10f7e 0x1b7c3528005001a 0xa540ea82830196))) (q (q (w 0x9f4258801a8507 0x3406582830f6e 0x222a141c2950dbe 0x1814141886103e2) (w 0x3c35280d9000a 0x1e52141c00103aa 0x2d5c17b8435032a 0xa120cac1b517c6)) (q (w 0x2aa142c24100fe 0x38a43978721032a 0x2fec27882a50536 0x233443888c103e2) (w 0x14302824d13de 0x5bc13d82830002 0x65613e82848157 0xf02141c1e11199))))) (q (q (q (q (w 0x2142c8450c92 0x21141428a3d0da2 0x2ae13d80ab0a96 0x3af20f3c46f03cd) (w 0x79c3a984a70282 0x2d145af4141849a 0xb5416c83510536 0x12a419685d5123a)) (q (w 0x14440a084ed09d2 0x21e42808b5705e6 0x20cc43e860503aa 0x155c1268bfb0d4a) (w 0x1e5c0ca87b88283 0x5040b2817502e6 0x9ec36f80010196 0x2ac43d87df10be))) (q (q (w 0x221465b80008283 0x21d20a0c0ab0282 0x2ae05581411c06 0x43645386df0219) (w 0x1164db81ad0089 0x27ac06d82a90a0e 0x140407b82068283 0x50444d82f517ea)) (q (w 0x20ec302810d0e62 0x218c44e80010aae 0x2ae13d80ab10ee 0x1b844aa8eb30159) (w 0xd400680f78d32 0x23340c141418cfa 0x5060dd814111ae 0xd1410f85fd04f1)))) (q (q (q (w 0x1b8434c85d9032e 0x60c46b417389a6 0x6ec0a0800f02e6 0x224c44781828283) (w 0x2ac01a81bb0282 0x1f0476a899a8283 0x2ac0a088c100aa 0x5ce63b81228283)) (q (w 0x27ac06a89ef02ca 0x1120bac57500f2 0x15bc4f5818381b6 0xaa40ba8893056a) (w 0x50405580350376 0x267406a81728283 0xefc27c419580f2 0x134c37085d9068a))) (q (q (w 0x81e370821c83cf 0xd141e1800d0371 0xd443088710bb2 0x15d40bc81948373) (w 0x354c3db803510c2 0x2ac0a081b90552 0x294c09141418002 0x1e44ce80d518ee)) (q (w 0x2b0c3cb41958aea 0x1ee40f3816502f6 0x65415482a7110a 0x2ac0a080011102) (w 0x6e6014887482f7 0x189452486091a55 0x221407e86350c72 0x220443d88750372)))))) (q (q (q (q (q (w 0x221207ec85f0376 0x21d407e82a90052 0x5ec055800110be 0x89c06f40298282) (w 0x3437381f7043e 0xa44ce867d09a6 0x3740ed40df8156 0x2ac01a802901be)) (q (w 0x1b9c2e286be81bf 0x7a41498b4c81fb 0x204c07e85f30036 0x5140cb83450196) (w 0xa400680df0532 0x20c00940df8156 0x37c43081db0107 0x37e05580350052))) (q (q (w 0x3f626986e7199d 0x34bc07e83ab0f15 0xeac11c41419aa6 0xb4c01d81ed070e) (w 0x2ac0a08028828b 0xaa40a2414181be 0x26745fd81458e62 0x20dc1548605049a)) (q (w 0x37c0a082b5006a 0x37e00080ab0052 0x19f426986e7044d 0x1a8c70287b88283) (w 0x1e5c0a0888501fa 0x1f7c3738d2f043e 0x37c055802909a6 0xa47a088748053)))) (q (q (q (w 0xa606f885f10f6 0xca408581ad11dd 0x9c01289568157 0x6a012c02d15d6) (w 0x1b7c065827d016e 0x4dc78640b78d32 0x25a44b3859881bf 0x91c24481b301ce)) (q (w 0x240c16a81050536 0x340b78afb164a 0x37c1a640fd800a 0x118423284d90c8e) (w 0x267411d89690532 0x35408c80e701e2 0x37e33e800d0d02 0x19f41268bfb01f9))) (q (q (w 0x41410040fd8052 0x32dc46b890301be 0x1a04014808501fa 0xb543d0828081fb) (w 0x466592831915f6 0x594002824d17f6 0x10ec6ea81b4826f 0xe1c016810f087e)) (q (w 0xa6c714872f0a52 0x240c01d82d5020e 0x4dc46287a50122 0x594126800517f6) (w 0x802048c0fd02ee 0x4de34080fd98ee 0x5940bb8d930231 0x32dc46080df026e))))) (q (q (q (q (w 0xa40428091117a 0xa0416a4091800a 0x1f0c0b78afb164a 0xa543e387c117f6) (w 0x246048824d000a 0x3544f580df114d 0xa543de820d04ba 0xa404280911146)) (q (w 0x2de33e80b68123 0x4140c68d91048d 0x8b448181a5036e 0x46604289b5136e) (w 0x5060c682250e5d 0xb540d281b70536 0x26dc11682330076 0x5940bb87a9136a))) (q (q (w 0x32dc4608bfb0232 0xa0c1268005010a 0x4660ac800d016e 0x41c714810f0a51) (w 0x240c01d82d508b6 0x32dc3e5816f03aa 0xa543e087c317f6 0xa408c824d000a)) (q (w 0x5144f541198122 0x46444e810d17f6 0x93400280910c0a 0x43606f81368123) (w 0x11fc08cc141036d 0x240c01d81a5020e 0x26d44db8233045a 0x154c5fd88c50f4a)))) (q (q (q (w 0x1e7a09bc54b049a 0x5dc09b88bd1d02 0x2143688367021a 0x2b3c5d8854b000a) (w 0x228a086c2951ea6 0x462086c10d0346 0x694083847f054a 0x8b4481803b05aa)) (q (w 0x2fec0b789b5136e 0x21465b88c10a9e 0xa0c2a5824d000a 0xb5414c83c08233) (w 0x5bc3e0854f08b6 0x46405b824d052a 0xa4048810d001a 0x9b463b820e8233))) (q (q (w 0x244086811912a2 0x301a048c029010a 0x1459280ef07aa 0x41430f40ef95f6) (w 0x235c18c89030f52 0x344ce89eb1062 0x3f2086c04309a6 0x10c34087cb02f2)) (q (w 0x27bc0b280fc8233 0x43406a81190d02 0x24426986d9052a 0x134c36c40918052) (w 0x354529820081fb 0x43663b8681133a 0x1e5a06fc0df048d 0x220406f81770632))))))))) (q (q (q (q (q (q (q (q (w 0x466154888481bf 0x2b843dc810d01be 0x244014808518ee 0x221405b87b881bf) (w 0x43400682a9054e 0x37e048802901be 0x37c02181190329 0x37c07e80910052)) (q (w 0x5bc07740438052 0x36406fc88f0123 0x36444480ef9126 0x224c36880c4821b) (w 0x1b4446041199146 0x4642a9889d03ba 0x436086854b1762 0x27f43a7878100ed))) (q (q (w 0x14045a98b571c52 0x76c1e0888b02de 0x1b1427882990552 0xa40868605069e) (w 0x364444888f111a 0x76c1e0888a80ef 0x13c414c82a9018a 0x1b4445541378a9e)) (q (w 0x4dc0ee88c100ca 0x4340ac807704ee 0xa8a03bc0430052 0x60c4ce410d82f2) (w 0xaa476081da826f 0xd444581370532 0xa8c10381aa826f 0x224c34082950632)))) (q (q (q (w 0x4dc2ff81db006a 0x4de01a8893056a 0x76c4ad8d530219 0x4dc373803501ba) (w 0x2b4279410d8052 0x1b9c203808504da 0x153c449888b006a 0xad401a810d0aa6)) (q (w 0xa6021802900ee 0x10c03bc90510e9 0x27da014c0010052 0x224a021c1650532) (w 0x4360cf82f90aa6 0x1260768049042d 0x7c2076c00f0121 0x3b443688b102de))) (q (q (w 0xf4407940ed801e 0x1d443858d4500d2 0x41c38386f90e52 0x26dc18c80331206) (w 0x226c4518033821e 0x32dc076406990c6 0x14ac034854b046e 0x1a611b854b089a)) (q (w 0xf8417a804906b5 0x140344049804a 0x15141a383c880d3 0x11a202cc0590a82) (w 0x13c4105803b0166 0x2ce4db816f136a 0xa413f80ed8a56 0x157c434809081e7))))) (q (q (q (q (w 0x4dc46280b2826f 0x3ce014852b01e6 0x184c0e2866914a1 0x28cc1548231114e) (w 0x1fc2ea817f0722 0xec3cd8541020e 0xc640d282571206 0x9342958059136e)) (q (w 0x228c431855f113e 0x141478585050a0e 0x16614a87bd0cf6 0x157c02c80331135) (w 0x1a407988631146 0x113400280290a56 0x1b4406280de8067 0xa411b80598232))) (q (q (w 0x12444540698066 0x3c06c88611126 0x9dc00280691a72 0x364077400f8066) (w 0x191c18985248067 0x52024ca9d0476 0x31dc02440158dc2 0x1262698203033a)) (q (w 0x3a034c03b02fd 0x141411b8f0b0092 0x17fc3e540498052 0x3c40b940df8f7e) (w 0x1e414a80df02f2 0x134c2ba8203002a 0x66450840df9a72 0xaa4079cb7501df)))) (q (q (q (w 0xbd446b89eb0e62 0x21b4458824d002a 0xa40248d3901be 0x7ac0344049801e) (w 0x7f42918477029e 0x63466e80db02f2 0x76c39882a913d6 0x34283823701ee)) (q (w 0xd400280290cf6 0x3c14a82a3049a 0x17fc0ed40df8092 0x157c06f888b0026) (w 0xd402488611126 0xc3409c400f801e 0xcec11f8085028e 0xd32024c3310236))) (q (q (w 0x21460481ff12ee 0x3c06fc33b047e 0x8fc02c40f78052 0x3dc00782770052) (w 0x36c07082fe80b3 0x10b40b682451bf6 0x46644580c5082e 0x156403281f31125)) (q (w 0x9dc02c80330232 0xce07b800f069e 0x474215835f05d5 0x353c19d80c3152e) (w 0x14f44e782b080b3 0xc1405282b08187 0x4cc29180cd0192 0x5e412481fd0246)))))) (q (q (q (q (q (w 0x98c15180d5031a 0x214362813513d6 0x30c0ed82a9049a 0xcc02c85051922) (w 0x34014800f047e 0x19ec2a2833f0187 0x3c014823f0a0a 0x32408d80c28193)) (q (w 0x75c27e40c38052 0xa8c370853d02f2 0x15642ff813503b6 0x224c12680c31116) (w 0xa4007823f00b2 0x3e0198035001a 0xa40078a4516cd 0x296c13581a08067))) (q (q (w 0x32c36f80510036 0x229c46680b280a3 0x5242f5852b00a2 0x157407940518052) (w 0x32dc431889b05ea 0xaa4126873113d6 0x3c019805100b3 0x4e460488508067)) (q (w 0x7e40a48085030e 0x196419d85eb0e66 0x3c019805196d6 0x276c32840338052) (w 0x1e64120862f07f2 0xbd42ae823d18fe 0x26e40ea84a91116 0x222443086df194e)))) (q (q (q (w 0x17ac33d80c503b6 0x1b42061c0290292 0x30c13b80590292 0x166019800f0052) (w 0x26dc0d2821900dd 0xa406281db1112 0xaa410a827680df 0x181402c834f00de)) (q (w 0x6a019c033001e 0x194c0fa8f0b0802 0x167c37384d31946 0x18418d891680b3) (w 0x3bc0c540618dce 0x18444582f50aba 0xaa439889eb02f2 0x2184041874503b6))) (q (q (w 0x9340068059006a 0x18409885cc80c3 0x5240198059006a 0x40068029001e) (w 0x21f40768028801f 0x1da019c00f10ee 0x3c0198029002a 0x1dc0ba803280c3)) (q (w 0x1860078061110a 0x1840a4805900ed 0x3c00680290066 0x5dc5ee400f8002) (w 0x19a42e480e28067 0x134c11d80a880b3 0x75c05684fa80c3 0x1be370853d14e2))))) (q (q (q (q (w 0x1de64382110489 0x8663281130041 0x31aa041cae10f8d 0x3541d2899d0532) (w 0x2a633584450882 0x19f405481b1193d 0x30e34c800f0846 0x32634086f70002)) (q (w 0x87c2318cc10041 0x108c33e89af0952 0x27bc46b4021801e 0x86061816f0042) (w 0x27ac398802b1205 0x22744538ae10156 0x6ec007842f0042 0x39439840218186))) (q (q (w 0x21c44f5813b019b 0x30c007842f0042 0x2bb2010c0010192 0x19f467081b1007a) (w 0xaa403e403d801a 0x267406a844280fb 0x1abc41883031042 0x6141a683031042)) (q (w 0x84489803d0dee 0x27aa010c00f0d02 0x19f464f403d819a 0x30e000800f0846) (w 0x407f813b0f79 0x2be11780ae8193 0x3363e5883111c1 0x2a205ec00d0179)))) (q (q (q (w 0xca072c00f0d32 0xa6441887a901ea 0x229c0b782d518fe 0x12a4007842301ca) (w 0x136426b801b09a6 0x3e404a40338186 0xcc414800e81cb 0x10bc0a8803c8067)) (q (w 0x3bfc49a889a807b 0x842af81c904be 0x108c154803d1146 0xcc26c84d70036) (w 0x3b600780c309a6 0x10bc064803d001d 0x113406184d3069e 0x20a401980ed001e))) (q (q (w 0x339c3de4033801e 0xf615482a7114e 0x111463280e90211 0x37c0e488710cd6) (w 0x27bc211867d0d8a 0x30c269800f0042 0x21449940218066 0x27bc43880c982b2)) (q (w 0x6c00780210602 0xcc06184d909ae 0x86007882902de 0x1ef444d82a704bd) (w 0x338445381010016 0x6c007803310c6 0x134c45184d909ae 0x218a076c0210186))))))) (q (q (q (q (q (q (w 0x134c01980210192 0x30c26c84d70036 0x68c07640ef801e 0x8443180ef1146) (w 0x40c06184d30066 0x134c019802110c6 0x1dba010c00f0186 0x26da019c0e701e2)) (q (w 0xb5471482d90416 0x30e01088d10ea6 0x11b425c84ed091e 0xec02040ed89da) (w 0x138446884af0eae 0xae401080ed079e 0xf3c24180c28083 0xae402084eb09d2))) (q (q (w 0x1060028021110e 0x30e2cd85970d91 0xb62076c4bb0081 0x98a077cba3167e) (w 0xa9416d81ed1442 0x2c2c27583cf01de 0x840768d610572 0x1d2076c041000a)) (q (w 0x1402080ed10fa 0x21a441780748083 0x5bc020802110e6 0x3b63b686cc8083) (w 0x1d2077c081174d 0x6ca079c0050186 0xb5414d88c90462 0x123c241816f05b2)))) (q (q (q (w 0x235207bc00502e2 0x1b3207bc0f702e2 0x74449340f9896e 0x40625b847881ff) (w 0x27f44b183cf0455 0x40e4ce82a500ba 0x5242de850501dd 0x41c37f40ef801a)) (q (w 0x348c01b88530213 0x4661268275049a 0x46445987ed01dd 0x4043ab8d73117e) (w 0x214c46481030412 0x120c24780f701fe 0x347401b81808207 0xb5413082670202))) (q (q (w 0x214c464810301b6 0x3e201bc0f701fe 0x34445d640f994d2 0x258c5db80f9117e) (w 0x21442988c91c52 0x11ec22f40f9854a 0x2ebc01c842902aa 0x2eb40e78bcb172e)) (q (w 0x56433f833b0092 0x35cc45f4039810a 0xa6414d803901f2 0x5bc01b886f05aa) (w 0x123c07b80ff085e 0x17ec41c40378906 0x237436f80cb04fa 0x3407b80ff006e))))) (q (q (q (q (w 0xdc6738882806f 0x1ba40e886868073 0xe433c803712be 0x22044d7885e81ef) (w 0x3e40c7868681f3 0x47c36e84a902de 0x3e60068679110e 0x257c07c8a831611)) (q (w 0xdc01c80f700a6 0x322c3e4403799ce 0x236a01bc171006e 0x1b5201cc037196e) (w 0xde01c8037196e 0x227201cc00d016d 0x31dc0b4405380aa 0x2de2e4801a80ab))) (q (q (w 0x2ec376814d0441 0x4ac3d340bb9a32 0x13dc200800681ef 0x9c207cc6ed09fa) (w 0x5e400380f700fe 0xeac3d340f78552 0x3dc27a840d01ff 0x3de0bc80f911b6)) (q (w 0x4060b88037114a 0x16c2a18973117d 0x2c410d81cd037e 0x22405a807f0172) (w 0x134425481791c92 0x235426988dd099a 0xdc45280070202 0xc643d3405b82e2)))) (q (q (q (w 0x40446a805b00ff 0x69c02a405b82e2 0x2c646a8203117e 0x21bc0588c7703c5) (w 0x235403f80b19202 0xdc452805b0202 0x284057407f82e2 0x1fc404388270592)) (q (w 0x7dc29a812d0406 0x28c7248429014a 0xd7433e84f51202 0x21e2ba807902f2) (w 0x23741ae88db01fe 0x5e4080805b00fe 0xde01b8171114a 0x50c77780a70035))) (q (q (w 0x2b843e4405b8dda 0xde0b8803700ff 0x1a82050c64d110d 0x7a2052c4cd09a2) (w 0x3416240a7801a 0x2d600688e8815f 0x186a07fc00d11f1 0x341854101801a)) (q (w 0x46600689688207 0x7d208fc00d0469 0x3413e412b801a 0x360068060825b) (w 0x7a030c0a500b5 0x2ee05d801f8dda 0x90a098c037134d 0x17b404d413389b2)))))) (q (q (q (q (q (w 0xdc03d88d48137 0x24a03dc8a510de 0x139a049c8dd006e 0x1b4c55e83cd0952) (w 0x25ec2e180af057a 0x32c36f812d1072 0x32dc33e88db0d32 0x24c03f803702de)) (q (w 0x237203dc8a500f6 0x24e46a88a5186e 0x22403881cd0171 0x1e9c0bb810107fe) (w 0x4cc11d88391d02 0x1fc042867d069e 0x24c46a824d19da 0x1c603d88a5117e))) (q (q (w 0x19a4044c5bd1d51 0x4641258bcb175e 0x2140ac80e701e2 0xcd4125409399ce) (w 0x42c08440af87e2 0x22cc3f680888173 0x42c05c83871a46 0xa641268853178a)) (q (w 0x22665b88db09e2 0x18ac320864b0c31 0x4a4215811f08c6 0xfc18388f310aa) (w 0x20e426d83710b86 0x220c1a78089175e 0x13c414c809319ce 0x1fc65b88db015e)))) (q (q (q (w 0x229446e8159010a 0xa9414d872f1622 0x237425d84f117f6 0x226452824d1192) (w 0x22401c89ef11b5 0x1c4452807f02de 0x15201cc8bf00f6 0x21bc45f88d50aaa)) (q (w 0xaa46d38b0480e3 0x15d40f3807911b6 0x5e4126807111ba 0x236a038c07f0072) (w 0x5e407c80898262 0x3dc038409380fe 0xfa038c07f0072 0xd3c1008d5f19d6))) (q (q (w 0x1fc01c807102f2 0x33b445f88d50bae 0x3201fc24d11ba 0x9340bc803f19da) (w 0x3603f803900e2 0x3f401fc09311b9 0x3601c8071001a 0x19fc1a084d104b5)) (q (w 0x1c60438f048073 0xe41df81c31b89 0xd04268865909ea 0x1e9a043c1790e86) (w 0x5e46d3816101a2 0x24e03d807f11aa 0x152404f80970c01 0xd1c08d80630cb2))))) (q (q (q (q (w 0x19fc6af812108e6 0x29c69d86cc812f 0x274046842b01a6 0x1e403681cb0382) (w 0x25c091816102ae 0x3fc25480930532 0x19fc3ec883907ba 0x5e400a82cd11ba)) (q (w 0x1fc006807b010e 0x2c403984f480db 0x4541ee80071072 0x5446e808700da) (w 0x1ec03f8179001a 0x70c2a440078112 0x17dc1a086590a7e 0xf74038867f0e86))) (q (q (w 0x1c46e84d30406 0x1ec03f8179001a 0x3405e803e800f 0x1672003c07b000e) (w 0xcec1b783cd006e 0x75a00ac007001a 0x237400a88a51a9e 0x8fc04280df06de)) (q (w 0x5600680070676 0x14412586f311b9 0x3400a833b006e 0x215201bc8a5000e) (w 0xdc6a787eb023a 0x1f3c19d80150ad6 0x1e0b8800d000e 0x392006c5a504a1)))) (q (q (q (w 0x19403b401581d2 0x1fd407082a91422 0x241444a40378922 0x127c00b4007800e) (w 0x1e0b88006802f 0x373201fc2a90ad1 0xbe4460400d801a 0x1f2c09787ba80a3)) (q (w 0x3d44008801a80cb 0x19a428282370006 0x2d940ad828a8023 0x1b634582a1049e) (w 0x1c66c9815d01d9 0xa6c093811705a9 0x95c01d80711bfe 0x1c6126827304ea))) (q (q (w 0x1c43b804110e9 0x230c010888c80e7 0x237c010889680ef 0x222401088a880f3) (w 0x223c01088d080f7 0x240c68386ca80ff 0xa9419282d2810f 0x3c4465480a88113)) (q (w 0x21a030c42300c2 0x1f02046c2a90d16 0x26da029c8c100a6 0x2dc4131404b8096) (w 0x11e02389b68127 0x353c04bc1d71755 0x22dc010888a813b 0x224c01088d8813f)))))))) (q (q (q (q (q (q (w 0x69425488908153 0x217a058c9b708a6 0x223a05ec861018a 0x3c05f40cb835e) (w 0x1b34319809881a3 0x26606186c902a6 0x1edc43280bb10d9 0x34e12988608177)) (q (w 0x21cc4548009110d 0x21ac01840df8042 0x25644a1814d0c9e 0x75c27980ad0602) (w 0x14f4370806f040a 0x19ac44c80e3129e 0x34419080d3025e 0x21ca018c00701be))) (q (q (w 0x1eea037c8610042 0x1d2068c7cd0042 0x22404c40d3800a 0x21842ae888a81c7) (w 0x3a6478889881cb 0x2aa44cb801b0b3e 0x324042800504ee 0x363409c40f1869e)) (q (w 0x225a07bc085103a 0x3dc13b80c701e2 0x1407440c7800e 0x3de003800f01e3) (w 0x3dc0ef88f100f5 0x31c042854b000a 0x37444b40c7800e 0x31dc49f40dd84ee)))) (q (q (q (w 0x77c4bb826f0852 0x152c06380dd0676 0x4745e540c7810a 0x228c19d8d4f0012) (w 0x152c04280c71126 0x3de00288f0818f 0x3e600380211592 0x170c25489930c4d)) (q (w 0x26c00d805b0802 0x3e456e86ed1dde 0x845648d390a96 0x66c00380c701ca) (w 0x14a063c007018e 0x21ec072c0f7052a 0x1dc44688450012 0x31e00380c7113a))) (q (q (w 0x3c44980e901b9 0x14003800b0092 0x98c0c6800c81f3 0x328a006c24d0552) (w 0x2b41fa80fd8256 0x22641a486e7003a 0x3a2006c54b001a 0x224c06e800d001e)) (q (w 0x3e4002800704ee 0x24d412c400d818e 0x29c0e48015012a 0x19bc134808b0846) (w 0x19fc28281670816 0x36c01d8e26803b 0x221c154803f0117 0x1400e824d01ee))))) (q (q (q (q (w 0x1c01085070a96 0x9a40528202807f 0xfc47880a8814b 0x340638005000e) (w 0x1b3420087d6807f 0x1f640bc85d50036 0x69408287cb0a82 0x9344db8903026a)) (q (w 0x7400f8079110a 0x19fc00385050816 0x15042ea8b8e803f 0x26dc01d81a5097a) (w 0x231405480e98112 0x1c0108505003e 0x33e44e0401f8cfe 0x3c54053818d0d3a))) (q (q (w 0x59c33485bd0102 0xfc00f88a3114e 0x141407c800d0cfe 0x14a006c0c70a96) (w 0xfe03b80f715c2 0x272006c007001a 0x2b2c74a888b010a 0x1c2ac86050a96)) (q (w 0x265c1f7836e80a7 0x3ec3ae80628103 0x91c0738095067e 0x240c0d281050912) (w 0x5e40408085136e 0x21d414a87bb00c7 0x21840058085001e 0x157c302854b04ee)))) (q (q (q (w 0x2760068053000e 0x274c08181c70245 0x88c00d8347181e 0xc00884f50072) (w 0x5e407b88710cd2 0x14142a582951eaa 0x217c0108ef90cfe 0x1243028863014a)) (q (w 0x14c04e80070abe 0x39403b4003801a 0x18140dd800b10f6 0x1c00685591156) (w 0x32400d40038006 0x23c444c800f0b3e 0x1c1a780850102 0x364468149000a))) (q (q (w 0x174c32886450ac5 0x2264007867b0bd6 0xaa44ce80d511e2 0x22340a48005000e) (w 0x374449800d0d4a 0x77a008c2771126 0x33d201cc149010a 0x41c57081791a36)) (q (w 0x346448180cd0216 0x10bc21181c9002a 0x33a414c8d3e802b 0x40c64940539026) (w 0x22143e58a1f02f2 0x2b840298871116a 0xd041a387d90036 0x240c0588105063a)))))) (w 0x52433f80f7002a 0xac0070072 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,52),(1,472934042410074165),(2,67),(3,983093),(4,123709488275657),(5,15369674953),(6,596755108909018371191567204405),(7,17114497145),(8,68916667428956650448011317),(9,1139536065151549513),(10,596756922814364763069954703413),(11,562996687229329437),(12,69827377815599),(13,14631420108),(14,1085494519158989013),(15,38552297681425551853136565155872292917),(16,17114521721),(18,4169432588350818525189),(20,140203169316985),(21,3099219652964123844614),(22,4630945797),(23,15033565232),(24,76473044160405536938459189),(25,1144000627015204990),(26,123703179010133),(27,37783064370525570580521010),(29,434183),(30,8265109736046195089461),(31,8486047265542841745461),(32,7933054824775393484853),(33,12685025441),(34,463925741227515922),(35,3911169142677811085356),(36,127008962699465),(37,3763433057752300273668),(38,15053115179580162408514),(39,30830043640635890933579780),(40,1035945570361876582),(42,7932671970977170382901),(43,108311694327940),(44,1148557008570163405),(45,1139543211977195735),(46,3959857172),(47,2515298597342057153912695135895557),(48,5132046384832818583202423997718581),(49,345766766337638050709806750985686983704629),(50,7896165816038547464220),(51,9371972933311506604117),(52,30225580730828577084637202),(53,3556941843),(54,572025876112646177),(55,900789202827526216),(56,572019282197397557),(57,8265096218099816497205),(58,69826102698050),(59,1035897191648772182),(60,1134976383652405334),(61,1008875593884500054),(62,7858875987483077419061),(63,69277353599062),(65,131951865233461),(66,1646729),(67,69827176136757),(68,434221),(69,30226281734128824303894549),(70,8523849781),(71,8892375602350102446216),(72,508965038519394357),(73,36876259343362904878915634),(74,9798992004),(75,70126220946840323301646472),(76,314470019275912677503720079404),(77,9445818460258180980943),(79,1026889992394014806),(80,9372081013107238641757),(81,1013428127551193233),(84,1080933187922559062),(85,57181517455367),(86,1148541615004549206),(87,132505581248713),(88,8560329699925943115829),(89,58280962170933),(90,981902929958609095),(91,1139541013222342862),(92,218257487486980),(93,626465669888756475189978005532),(94,963886881912619080),(95,1144053407936053374),(96,262472003489934794403223273493),(97,1040491),(98,8322211925),(101,117656066662507),(103,20771337580030681127386425495774412844),(104,702630819223224348),(105,8523694177),(107,508966138500685841),(108,6980034645),(110,1085485166262747222),(111,7932667471775052496968),(113,314470019275912677503720136750),(116,5152341178370962201361571170304053),(117,69827377405997),(118,69825297031215),(119,76473561187227784720007325),(120,9371909828491032051765),(121,1040481),(123,69827377807413),(126,633902378027490739008487276752),(134,76473413563726246045360213),(135,55531041890309),(140,968384434159108228),(146,1031448024156020871),(157,8389042205),(158,76473560948477622452265028),(159,69827377405981),(164,16175145191),(165,76775202215699644704063548),(172,16175145161),(175,1013427024683917365),(176,9150305718973622263861),(177,1040453574143393942),(196,76775940166527386445865045),(201,1139477232621379657),(212,69825900986415),(219,1044931881714614408),(222,1139542661550219398),(228,127008023134343),(233,247607957346947703477347999750),(236,8892362091552159899794),(237,138552828133500),(240,8389484597),(242,2292174754193703449684779915591684),(247,572014334193319983),(253,9445818456959176261792),(256,9150490372056036835381),(276,454910295165779973),(283,15638257893),(287,15638257865),(288,16174686353),(291,110511657238676),(293,132505111437510),(296,1062976521022120100),(298,1080950232232018052),(299,7583735853),(307,3911092578734896873490),(310,1085493418036633736),(311,4888635186366170635840295462305888),(315,15034138720),(327,9371959417022582866041),(330,5704687645),(337,8301998720048258031644),(396,925713),(400,1139533865389334624),(420,77077913371533560258347208),(435,9298240003512342618217),(451,14647097636781151133702),(505,1139528367697264668),(527,14610325736477352624161),(551,4685981958661636546583),(552,46733271146501),(563,1013428127551529110),(575,3689646084756466712582),(580,905311496569012357),(606,345767763420896643920314199892274473918470),(632,794684),(660,1823994134176776196),(670,140204712927451),(744,1135039063399170220),(755,8389607469),(767,4612194982366664106037),(786,8389042224),(804,1548385),(843,1148557009039925461),(872,8560320643241886785589),(899,1842008532686258180),(916,30830043577577798159613956),(919,1783483730447679532),(922,1842030525603495980),(923,2271773491464582780496249394085892),(1004,1108009218089869462),(1010,9371905371622259269685),(1011,138548934516756),(1033,1139543211977056444),(1037,4685936918816468164647),(1054,1085493419378811013),(1060,1139543211977023648),(1069,9371981942711529709673),(1070,9445872508401713062036),(1138,8523849822),(1144,572025878998433845),(1146,69827176570983),(1153,434198),(1154,712757),(1159,69827377725500),(1178,125908377247892),(1187,8523849838),(1192,8486529217774857560160),(1209,69826572509278),(1222,1148557008301629628),(1228,29140413816852),(1230,4026966036),(1242,794672),(1243,434214),(1248,4026966052),(1250,563007134804353069),(1252,454914145604223049),(1269,8389042196),(1271,8389042208),(1292,382843355278901268),(1309,4501275802401721557015),(1313,9298194966416557285481),(1316,68727664902197),(1330,572013783833829449),(1337,9445818456958974943392),(1379,9372026978707803414633),(1392,434205),(1412,8523726945),(1423,8523227183),(1432,64383048427813251870597268),(1447,468429892288651341),(1450,3837386691975651647561),(1479,8523726907),(1480,1148557009576927420),(1496,1080990369707925609),(1533,6912622639),(1595,1237045),(1604,6510051357),(1605,6509994013),(1612,981897982155915292),(1627,8389402677),(1645,69827377766487),(1650,139102516822173),(1651,139102651064477),(1652,9335137996365679403184),(1676,139102651064468),(1688,1144032512986611838),(1691,139652338819167),(1695,1450044),(1698,508963937866604583),(1703,1040455223679312073),(1707,4464566973385440542788),(1719,77380587593335931865243849),(1721,6912647215),(1752,8523595814),(1766,69827377856572),(1768,12684795957),(1772,454910297112125460),(1793,794711),(1812,1819512527668027438),(1825,20605184107795874617124120365495451668),(1827,74357830281905344559308966),(1832,139102516387987),(1843,1148557008704381135),(1847,572025879736918069),(1861,1157564208629399648),(1869,139644487000149),(1876,1139544861982810300),(1889,1139543211977023645),(1911,1153060607929049303),(1914,9224371949235441213587),(1931,633901772974222060490687414333),(1955,14295793821),(1964,9371981927318366920809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2506472 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1ac0c8804f136d 0x1415489eb1382 0x33a402184fc8073 0x26c00d84011026) (w 0xe403c8e8b1dde 0x1c0a48015013e 0x21411f8096802b 0x3b40ae82d88087)) (q (w 0x41c0878729163e 0xec3e38ce71102 0x235c4db8ae11206 0x1c054800501ee) (w 0x5600880151162 0x5401fc03f000d 0x1c1c02680ec802b 0x43c5a781070e52))) (q (q (w 0x218c03982f51aae 0x1ef418e833b19ce 0x240c058803b114e 0x1447889b715c2) (w 0xc03d8149113e 0x228c44d8007113a 0x18a008c011002a 0x21843dd8085047e)) (q (w 0x39bc44b801315c2 0x222c13b86050d8a 0x26346e8885c802b 0x181403e88970dc2) (w 0x5444c800f1116 0xc4468277000e 0x353c02140158022 0x4406180708087)))) (q (q (q (w 0x108c0e481bc809f 0xe4c0f28dd880a7 0x12c00d80d51a8a 0x41c05181610fb2) (w 0xec48187ab020a 0x3440bc8319136e 0x14c443829500be 0x14340803900f2)) (q (w 0x10c037867f00fe 0x1c010860500ee 0x44001804f013e 0x2c2001c007002a) (w 0x4200ac33b047e 0xc03d889f00e2 0x135407e4003800e 0x22641a486e707ea))) (q (q (w 0x37411b800d11e2 0xc002888d1126 0x12407b801e801b 0x460068003046e) (w 0x221c154808b13d5 0x7c054824d003a 0xfc11b80490022 0x14003800d0042)) (q (w 0x1c2006c0030a0e 0x1a2008c00d111e 0x9442e881eb00d6 0x35449a89c1031a) (w 0x1435282a9133a 0x2da00ec24d0a0e 0x225c34b8e670a7a 0x4444c800f003a))))) (q (q (q (q (w 0x18140018007111a 0x30c0744011801a 0x19fc11b80070042 0x3430280110a0a) (w 0x11fa00ec03f0006 0xec48184bd020e 0x1fc00289b704ae 0x1c30280210cfe)) (q (w 0x7403b82370a0a 0x141c003800d0022 0x391c077400d8006 0x1ef40d286691146) (w 0x2b844db88a700e2 0x141411b889f011a 0x9dc44e867f00f6 0xe003800d0006))) (q (q (w 0x3606a80f50fcd 0xa8a008c9050005 0x1c226817915c2 0x14ac7018010803b) (w 0xe60598010803f 0x1c295801f00fe 0x98c0158264803f 0x34dc21181628057)) (q (w 0x11c10986cd0952 0xec061802b0536 0x414645808904e6 0x10bc29580111206) (w 0xfe00f86c5049a 0x10e12681110055 0x105c36889c900cd 0x336c44380a110e6)))) (q (q (q (w 0x1a94003800f09be 0x14ac008800f01e2 0x2fa023c007007e 0x1260ed80cb00ea) (w 0xaa411b80a10295 0x14352804711e2 0xfc2958011001e 0x3c0028049000e)) (q (w 0x1c01f852b0022 0x3c01b8886808f 0x144788007049a 0x3643688ac6806f) (w 0x1c00788871132 0x1401b860511e2 0x3c0658038801f 0x44023834f047e))) (q (q (w 0x3e003803f0a56 0xfc00780150081 0x7c003852b0022 0x9405c8902801f) (w 0xa6c3978b910152 0x2fec44780050532 0x19ac0038557049a 0x32dc44b84f11132)) (q (w 0x1c037800f00ee 0xa942784011920a 0xac13a40118022 0x155c126813b0156) (w 0x1e6200ac2a9000e 0x2b406b84f702fa 0x1b8434b80590b4a 0x37444b80a90026)))))) (q (q (q (q (q (w 0x544448899000e 0x1bc2ab842f0022 0x1c007890500ee 0x69469f81b68023) (w 0x2a40c6815904e6 0x214154807d1382 0x2c04f854f049a 0x3c48280770022)) (q (w 0xa6409e4013800e 0xbbc0b7863f05aa 0x1946728f47082a 0x225c018866b1916) (w 0x14041a7842f0026 0x44005809f0a9e 0x3c4828077049a 0x12cc5324011800e))) (q (q (w 0x24c1dc80c08027 0x267447289470b62 0x2184005888b1b9a 0x223c217824d002a) (w 0x223400882a90d16 0x15a00fc00f120a 0x22247a38e5102be 0x1cbc05c802301a6)) (q (w 0xec032802b0536 0x1457080891206 0x7c44b888f085e 0x2234008824d0352) (w 0x46003800f120a 0x10a00fc189110d 0xd4481813f0552 0x7c011ccdb04ee)))) (q (q (q (w 0x3c00886810052 0x4c0c94025800e 0x1c0ed8051017a 0xa4340801f004a) (w 0x4e003800f0022 0x221c1478e9b04ed 0x1c00780110052 0x8e0038023003f)) (q (w 0x96259881b1b61 0xfcc761844f1101 0x41412380d51332 0xc8400e824d1206) (w 0x2202018c007004a 0x7401885531092 0x14406280250642 0x1c007802303b6))) (q (q (w 0x4e00f80130022 0x33c4f78a3b1205 0x1ac44a3849b0bc2 0x35cc126800501d6) (w 0x223444782a90d16 0x1c00780291132 0x76009801110ea 0x13403685e70e69)) (q (w 0xaa4345800505aa 0x226444780d2803f 0x3c00880290026 0xe1c7214023800e) (w 0x18d43488b550e5e 0x25cc5c780990c66 0x37444985d711ea 0x7444780050046))))) (q (q (q (q (w 0x223412681a90112 0x3c01488990076 0x4c43a8007052a 0x2c2406e40238022) (w 0x26dc011810d0a5e 0x740ed888d10ea 0x4401480131132 0x342008c007001e)) (q (w 0x32dc03c8ce71912 0x113401084230fca 0x1e2009c0070022 0x4c06f8d19002a) (w 0x267406a88c3085e 0x8422684230fca 0x4e003800f0022 0x7c472401581e6))) (q (q (w 0xaa4524890f073e 0x66001868b0032 0x76008844d0186 0x41467380610f8d) (w 0x2cc200fc0091206 0x7c00687cb02f2 0xac14c803d0012 0x2b8448180550076)) (q (w 0xc211842f049a 0x5400e8011089a 0x63450c40098026 0x14a40db802d01c2) (w 0x6940838e2902b2 0xec16a80a9045a 0x26d40b789b704ea 0x21422680050122)))) (q (q (q (w 0x230c1268bfb11a2 0x1c00780110042 0x10401080f3110e 0x3600380090022) (w 0x122412580e70231 0x235c0bc84070402 0x4400386810f96 0x1ee476188808027)) (q (w 0x14a411488b0802b 0x267404a8e29024a 0x80424480d501ce 0x1434081791d86) (w 0x326200ec24d000e 0x1bb40ac8eef1ade 0x3c5a00ec01d0106 0xac44086ed1dde))) (q (q (w 0x8e00988a6803f 0xba00ac01510ed 0x5640db822d0482 0x119c00e40259146) (w 0x54133818d004a 0x26402a85d50046 0x30c004834f010a 0x9340f7808915c2)) (q (w 0xec226800d0006 0x41c4db81a5020a 0x1b2200ac0111206 0x10ec1ab86350a62) (w 0x984294802d004e 0x1cda00ec0051c52 0xb54169869302d6 0x74011c08708a2))))))) (q (q (q (q (q (w 0x2214438826700aa 0x7bc4db80890186 0xec2268003049a 0x960088903020e) (w 0x21dc0bc8055003d 0x8a00fc24d0f72 0x240c083803b0112 0x218c08780ba8047)) (q (w 0x8c714801d0a52 0xec4db8ae1000a 0x30c481810704ce 0x1134001824d03de) (w 0x7416a40238022 0x175c4b980e302ba 0x9400f82670046 0x30c0048107002a))) (q (q (w 0x7bc4db890315c2 0x11340068003049a 0x7ea00ac0110076 0x8a4294401d94e6) (w 0x26740928e29013e 0x1a0410080d50066 0x93401088d1000a 0x7e0bc8007089a)) (q (w 0x767458eef0039 0x58439780d500b9 0x95c02f87ab0172 0x41c00f806f0632) (w 0x1a0413a803b020a 0x9345fd88d1000a 0x5e400e80a90006 0x24443829501a2)))) (q (q (q (w 0x3403c807b0042 0x1c008844d002a 0x442268018802b 0x6600a81e1001a) (w 0x17fc4e280b9083d 0x11413a89ef0c4a 0x9345fd82a9000a 0x221c4f580e101b6)) (q (w 0x3400180150032 0x44010844d0012 0x44c0ec4009800e 0x229c52183670026) (w 0x240018553001e 0x36008844d000e 0x240c01d829903a5 0x9b41378ea90112))) (q (q (w 0x254445186690b7a 0x9342a5800f000a 0x1c00185530a9e 0x160428011089a) (w 0x31dc2448255048d 0x5e47618bb1024a 0x240038011001e 0x3bbc05a824a8027)) (q (w 0x1efc376840704da 0x3400280130f8e 0xc2a9854f010a 0x4422680070012) (w 0x2ec431400581e6 0x155c2a7800510e2 0x113407980030aa6 0x2b8400380090022))))) (q (q (w 0x19247544003811a 0x1b4403c86690b7a 0x160038011089a 0x34400b805b00f1) (w 0xbbc231864b1dea 0x76404784cd1a62 0x10a4002807b107a 0x221c13680af0036)) (q (w 0x154c00580850152 0xc461885b1eb2 0x113400780090a96 0x400380110042) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h12 h15 h20 h27 h28 h32 h44 h58 h59 h64 h76 h79 h92 h108 h110 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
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
  have u211 := (R u212 Z3335 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4025 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1109 85),Z2051,Z2856⟩,⟨⟨(R u76 Z185 76),Z4120,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u92 (R u76 Z1440 76) 92),(R Z2325 u110 110),Z3052⟩,⟨Z504,Z1737,(R u57 Z2490 57),Z3322⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),Z2691,Z3825⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4043,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1167 85),Z2086,Z2899⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4136,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1507,Z2349,(R u121 Z3144 121)⟩,⟨(R u92 (R u76 Z605 76) 92),Z1771,Z2589,Z3491⟩,⟨Z929,(R u101 Z1932 101),(R u101 (R u85 Z2745 85) 101),Z3912⟩⟩,⟨⟨⟨Z87,Z4088,Z87,Z87⟩,Z1220,(R (R Z2164 u108 108) u110 110),(R u121 Z2930 121)⟩,⟨⟨(R u1 Z415 1),Z4152,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1544,(R u15 Z2398 15),(R Z3209 u110 110)⟩,⟨Z690,Z1808,Z2642,Z3604⟩,⟨(R u92 Z1023 92),(R u101 Z1995 101),Z2792,Z3954⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4104,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1305,(R Z2218 u108 108),(R u121 Z2973 121)⟩,⟨Z479,(R u37 (R u1 Z1672 1) 37),Z2437,Z3293⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),Z1850,Z2674,Z3690⟩,⟨(R u85 Z1066 85),Z2028,Z2823,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4029 u20 20),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1129,Z2055,Z2863⟩,⟨⟨Z288,Z4124,Z288,Z288⟩,(R u21 Z1456 21),Z2335,Z3105⟩,⟨(R u27 Z528 27),Z1752,Z2548,Z3328⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1894 101),Z2695,Z3870⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4047,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1171 85),(R u121 Z2102 121),Z2907⟩,⟨⟨Z372,Z4140,Z372,Z372⟩,(R u32 Z1513 32),Z2382,Z3168⟩,⟨Z650,Z1775,Z2593,Z3505⟩,⟨(R u27 Z954 27),(R u101 Z1941 101),Z2765,Z3916⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4092,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1232 u96 96),(R Z2168 u110 110),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z443 65),Z4156,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1548 u96 96),(R u15 Z2402 15),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z702,Z1813,Z2646,Z3639⟩,⟨(R u92 Z1030 92),(R u101 Z2000 101),Z2796,Z3958⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4108,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2222,(R u121 Z2977 121)⟩,⟨(R u76 Z489 76),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3301⟩,⟨(R u15 Z781 15),(R Z1865 u108 108),Z2678,Z3747⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2033,Z2830,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4033 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1141 21),Z2060,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z300,Z4128,Z300,Z300⟩,(R u85 Z1482 85),Z2341,(R u57 Z3117 57)⟩,⟨(R u27 Z532 27),Z1756,(R (R Z2563 u58 58) u178 178),Z3384⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),Z2699,Z3901⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4080,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1191 32),Z2122,Z2911⟩,⟨⟨Z401,Z4144,Z401,Z401⟩,Z1518,Z2387,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z665 u69 69) u79 79),Z1788,Z2613,Z3522⟩,⟨Z969,(R u37 Z1960 37),Z2770,Z3944⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4096,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1245 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1620 32),Z2413,Z3258⟩,⟨(R Z720 u110 110),Z1819,Z2650,Z3651⟩,⟨(R u21 Z1044 21),Z2017,Z2803,(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z177,Z4112,Z177,Z177⟩,Z1339,(R u37 Z2284 37),(R u121 Z2981 121)⟩,⟨(R u76 Z496 76),Z1723,Z2471,(R Z3312 u96 96)⟩,⟨(R u32 Z791 32),(R Z1870 u108 108),Z2682,Z3769⟩,⟨(R u21 Z1080 21),Z2043,Z2840,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4039,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1157 85),(R u57 Z2070 57),Z2887⟩,⟨⟨Z333,Z4132,Z333,Z333⟩,Z1500,Z2345,(R u121 Z3132 121)⟩,⟨(R u92 (R u76 Z594 76) 92),Z1761,Z2579,Z3420⟩,⟨Z922,(R u37 Z1908 37),(R u37 (R u21 Z2719 21) 37),Z3908⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4084,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1205 u20 20),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨⟨Z405,Z4148,Z405,Z405⟩,Z1532,(R u15 Z2391 15),(R Z3205 u110 110)⟩,⟨(R (R Z670 u69 69) u79 79),Z1798,(R (R Z2619 u59 59) u179 179),Z3546⟩,⟨(R Z988 u91 91),(R u37 Z1972 37),Z2777,Z3950⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1280 121),(R (R Z2196 u59 59) u171 171),(R u121 Z2942 121)⟩,⟨⟨Z466,Z4164,Z466,Z466⟩,(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),Z2425,Z3262⟩,⟨(R u15 Z725 15),(R (R Z1843 u44 44) u164 164),Z2658,Z3666⟩,⟨(R u85 Z1061 85),Z2022,Z2812,Z3991⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4116,(R u76 Z181 76),(R u76 Z181 76)⟩,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R u101 Z2316 101),(R u121 Z3028 121)⟩,⟨(R u76 Z500 76),Z1728,(R Z2485 u110 110),Z3317⟩,⟨(R u76 Z816 76),(R u37 Z1878 37),Z2686,Z3817⟩,⟨(R u85 Z1104 85),Z2047,Z2850,(R Z4021 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4026 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1110 85),Z2052,Z2858⟩,⟨⟨Z186,Z4121,Z186,Z186⟩,(R (R u92 (R Z1442 u91 91) 92) u96 96),Z2330,(R u92 Z3091 92)⟩,⟨Z505,Z1749,Z2511,Z3323⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1890 101),Z2692,Z3854⟩⟩,⟨⟨⟨Z35,Z4044,Z35,Z35⟩,(R u85 Z1168 85),(R u121 Z2093 121),Z2902⟩,⟨⟨Z353,Z4137,Z353,Z353⟩,Z1510,Z2351,(R u121 Z3150 121)⟩,⟨(R (R u76 Z613 76) u108 108),Z1772,Z2590,Z3495⟩,⟨Z930,(R u101 Z1934 101),(R u101 (R u85 Z2746 85) 101),Z3913⟩⟩,⟨⟨⟨Z88,Z4089,Z88,Z88⟩,Z1221,(R (R Z2165 u108 108) u110 110),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z434 65),Z4153,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1545,Z2399,(R Z3210 u110 110)⟩,⟨Z698,Z1809,Z2643,Z3613⟩,⟨(R u92 Z1024 92),(R u101 Z1996 101),Z2793,Z3955⟩⟩,⟨⟨⟨Z139,Z4105,Z139,Z139⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2219 u108 108),(R u121 Z2974 121)⟩,⟨(R Z480 u12 12),(R u37 (R u1 Z1677 1) 37),Z2439,Z3295⟩,⟨(R (R (R u15 Z749 15) u31 31) u143 143),Z1851,Z2675,Z3703⟩,⟨(R u85 Z1068 85),Z2029,Z2824,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4030 u20 20),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1130 21),Z2056,Z2869⟩,⟨⟨Z291,Z4125,Z291,Z291⟩,(R (R Z1470 u31 31) u157 157),Z2336,(R u57 Z3106 57)⟩,⟨(R u27 (R u15 Z529 15) 27),Z1753,Z2553,Z3351⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1895 101),Z2696,Z3896⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4048,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1180,(R u121 Z2106 121),Z2908⟩,⟨⟨Z395,Z4141,Z395,Z395⟩,(R u32 Z1514 32),Z2383,Z3178⟩,⟨Z651,Z1784,Z2594,Z3517⟩,⟨Z955,(R Z1957 u110 110),Z2766,Z3917⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1235,(R (R Z2169 u108 108) u110 110),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z446 65),Z4157,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1600 u79 79) u91 91) u96 96),Z2403,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z705,Z1814,Z2647,Z3644⟩,⟨(R u92 Z1032 92),Z2009,Z2797,Z3959⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4109,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u92 Z1315 92),Z2276,(R u121 Z2978 121)⟩,⟨Z491,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3302⟩,⟨(R u32 (R u15 Z785 15) 32),(R Z1866 u108 108),Z2679,Z3749⟩,⟨Z1076,Z2034,Z2837,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4036,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1142 21),Z2061,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u15 Z305 15),Z4129,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u85 Z1487 85),Z2342,(R u57 Z3118 57)⟩,⟨(R u76 Z542 76),Z1757,(R (R Z2565 u58 58) u178 178),Z3412⟩,⟨(R Z904 u20 20),Z1905,Z2700,Z3904⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4081,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1196 32),Z2124,(R u57 Z2923 57)⟩,⟨⟨Z402,Z4145,Z402,Z402⟩,Z1519,Z2388,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z666 u69 69) u79 79),Z1791,(R (R Z2615 u59 59) u179 179),Z3524⟩,⟨Z972,(R u37 Z1961 37),Z2771,Z3947⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4097,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 (R u27 Z1248 27) 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2939 121)⟩,⟨⟨Z455,Z4161,Z455,Z455⟩,(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),Z2414,Z3259⟩,⟨(R Z721 u110 110),Z1824,Z2652,Z3661⟩,⟨(R u21 Z1046 21),Z2018,Z2804,Z3983⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4113,(R u76 Z178 76),(R u76 Z178 76)⟩,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R u37 Z2287 37),(R u121 Z2982 121)⟩,⟨(R u76 Z497 76),Z1724,(R (R Z2482 u108 108) u110 110),(R Z3313 u96 96)⟩,⟨(R u32 Z793 32),(R u37 Z1873 37),Z2683,Z3810⟩,⟨(R u21 Z1081 21),Z2044,Z2841,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4040,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1158 85),(R u57 Z2074 57),Z2888⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4133,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u32 Z1501 32),Z2346,(R u121 Z3137 121)⟩,⟨(R u92 (R u76 Z597 76) 92),Z1763,Z2580,Z3447⟩,⟨Z924,(R u37 Z1910 37),(R u37 (R u21 Z2720 21) 37),Z3909⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4085,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1214,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨Z406,Z4149,Z406,Z406⟩,Z1533,(R u15 Z2392 15),Z3206⟩,⟨Z671,Z1799,Z2625,Z3547⟩,⟨Z1016,(R u101 Z1985 101),Z2778,Z3951⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4101,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1282 u91 91),Z2207,(R u121 Z2943 121)⟩,⟨⟨Z469,Z4165,Z469,Z469⟩,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2432 u79 79),Z3263⟩,⟨(R u15 Z728 15),(R (R Z1844 u44 44) u164 164),Z2659,Z3668⟩,⟨(R u85 Z1062 85),Z2023,Z2813,Z3992⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4117,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u92 (R u76 Z1434 76) 92),(R u101 Z2317 101),(R u121 Z3036 121)⟩,⟨(R u76 Z501 76),Z1729,(R Z2486 u108 108),Z3318⟩,⟨Z818,(R u37 Z1879 37),Z2687,Z3820⟩,⟨(R u85 Z1106 85),Z2048,Z2851,(R Z4022 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4027 u20 20),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1111 85),Z2053,Z2859⟩,⟨⟨(R u76 Z187 76),Z4122,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1447,Z2332,(R u92 Z3096 92)⟩,⟨Z512,Z1750,(R u121 Z2516 121),Z3325⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),Z2693,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4045,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1169 85),(R u121 Z2096 121),Z2905⟩,⟨⟨Z363,Z4138,Z363,Z363⟩,(R u32 Z1511 32),Z2353,Z3158⟩,⟨Z618,Z1773,Z2591,Z3496⟩,⟨Z936,(R u101 Z1937 101),Z2753,Z3914⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4090,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1224,(R (R Z2166 u108 108) u110 110),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z437 65),Z4154,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1546,(R u15 Z2400 15),Z3211⟩,⟨Z699,Z1810,Z2644,Z3632⟩,⟨(R u92 Z1026 92),(R u101 Z1997 101),Z2794,Z3956⟩⟩,⟨⟨⟨Z141,Z4106,Z141,Z141⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2220 u108 108),(R u121 Z2975 121)⟩,⟨(R Z481 u12 12),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3296⟩,⟨Z777,Z1856,Z2676,Z3742⟩,⟨(R u85 Z1069 85),Z2030,Z2826,Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4031 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1132 21),Z2057,Z2872⟩,⟨⟨Z293,Z4126,Z293,Z293⟩,(R u85 Z1475 85),Z2339,(R u57 Z3111 57)⟩,⟨(R u15 Z530 15),Z1754,Z2560,Z3352⟩,⟨Z883,(R u101 Z1896 101),Z2697,Z3899⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4049,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,(R u121 Z2109 121),Z2909⟩,⟨⟨Z399,Z4142,Z399,Z399⟩,(R u32 Z1515 32),Z2385,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z654,Z1785,Z2600,Z3519⟩,⟨(R u27 Z956 27),Z1958,Z2767,Z3942⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4094,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 (R u27 Z1239 27) 57),Z2170,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1602 u79 79) u91 91) u96 96),Z2409,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z709,Z1817,Z2648,Z3645⟩,⟨(R u92 Z1033 92),Z2011,Z2798,Z3960⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4110,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u92 Z1325 92),(R u37 Z2278 37),(R u121 Z2979 121)⟩,⟨Z492,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3304⟩,⟨(R u15 Z786 15),(R Z1868 u108 108),Z2680,Z3752⟩,⟨(R u21 Z1077 21),Z2035,Z2838,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4037,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1154 u31 31) u151 151),Z2064,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z323 u5 5),Z4130,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1490 85),Z2343,(R u57 Z3124 57)⟩,⟨(R u76 Z547 76),Z1758,(R (R Z2566 u58 58) u178 178),Z3415⟩,⟨(R Z906 u20 20),(R u37 Z1906 37),(R u37 (R u21 Z2710 21) 37),Z3905⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4082,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1197 32),Z2135,(R u57 Z2924 57)⟩,⟨⟨Z403,Z4146,Z403,Z403⟩,Z1520,(R u15 Z2389 15),Z3197⟩,⟨(R (R Z668 u69 69) u79 79),Z1796,(R (R Z2616 u59 59) u179 179),Z3525⟩,⟨Z981,(R u37 Z1969 37),Z2774,Z3948⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4098,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 (R u27 Z1251 27) 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨⟨Z459,Z4162,Z459,Z459⟩,(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),Z2416,Z3260⟩,⟨(R Z722 u110 110),(R (R Z1839 u44 44) u164 164),Z2653,Z3663⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2019,Z2806,Z3984⟩⟩,⟨⟨⟨Z179,Z4114,Z179,Z179⟩,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R u37 Z2290 37),(R u121 Z3026 121)⟩,⟨(R u76 Z498 76),Z1726,(R (R Z2483 u108 108) u110 110),(R Z3315 u96 96)⟩,⟨(R u32 Z797 32),(R u37 Z1874 37),Z2684,Z3813⟩,⟨(R u21 Z1083 21),Z2045,Z2842,(R Z4017 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1159 85),(R u57 Z2076 57),Z2893⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4134,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u32 Z1503 32),Z2347,(R u121 Z3138 121)⟩,⟨(R u92 (R u76 Z599 76) 92),Z1765,Z2586,Z3488⟩,⟨Z925,(R u37 Z1911 37),(R u101 (R u85 Z2736 85) 101),Z3910⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4086,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1215,(R (R Z2142 u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z408 1),Z4150,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1536,Z2394,(R Z3207 u110 110)⟩,⟨Z675,Z1800,Z2626,Z3550⟩,⟨(R u92 Z1017 92),(R u101 Z1986 101),Z2790,Z3952⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4102,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,Z2214,(R u121 Z2944 121)⟩,⟨⟨Z477,Z4166,Z477,Z477⟩,Z1659,(R Z2434 u79 79),Z3291⟩,⟨(R u15 Z731 15),Z1845,Z2661,Z3670⟩,⟨(R u85 Z1064 85),Z2025,Z2814,Z3994⟩⟩,⟨⟨⟨Z183,Z4118,Z183,Z183⟩,(R u92 Z1435 92),(R u101 Z2320 101),(R u121 Z3037 121)⟩,⟨Z502,Z1732,(R (R Z2487 u108 108) u110 110),Z3319⟩,⟨(R u76 Z821 76),(R u37 Z1882 37),Z2689,Z3823⟩,⟨(R u85 Z1107 85),Z2049,Z2852,(R Z4023 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4028 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1112 85),Z2054,Z2862⟩,⟨⟨Z284,Z4123,Z284,Z284⟩,(R u21 Z1452 21),Z2333,(R Z3099 u108 108)⟩,⟨(R u27 (R u15 Z524 15) 27),Z1751,Z2541,Z3327⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1892 101),Z2694,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4046,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1170 85),(R u121 Z2100 121),Z2906⟩,⟨⟨Z371,Z4139,Z371,Z371⟩,(R u32 Z1512 32),Z2354,Z3166⟩,⟨(R Z643 u5 5),Z1774,Z2592,Z3500⟩,⟨(R u27 Z953 27),(R u101 Z1938 101),Z2764,Z3915⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4091,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1227,(R Z2167 u108 108),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z440 65),Z4155,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1547 u96 96),(R u15 Z2401 15),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z700,Z1811,Z2645,Z3635⟩,⟨(R u92 Z1029 92),(R u101 Z1998 101),Z2795,Z3957⟩⟩,⟨⟨⟨Z148,Z4107,Z148,Z148⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2221 u108 108),(R u121 Z2976 121)⟩,⟨(R u76 Z486 76),(R u101 (R u65 Z1692 65) 101),(R (R Z2457 u44 44) u176 176),Z3298⟩,⟨(R u32 (R u15 Z780 15) 32),Z1857,Z2677,Z3746⟩,⟨(R u85 Z1073 85),Z2031,Z2829,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4032 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1133 21),Z2058,Z2875⟩,⟨⟨(R Z296 u69 69),Z4127,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1481 85),Z2340,(R u57 Z3112 57)⟩,⟨(R u27 (R u15 Z531 15) 27),Z1755,(R (R Z2562 u58 58) u178 178),Z3359⟩,⟨Z901,(R u101 Z1898 101),Z2698,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4079,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1190 32),Z2117,Z2910⟩,⟨⟨Z400,Z4143,Z400,Z400⟩,(R u32 Z1516 32),(R u15 Z2386 15),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z663,Z1787,Z2601,Z3521⟩,⟨(R Z959 u20 20),(R u37 Z1959 37),Z2768,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4095,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1242 57),Z2188,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1604 u79 79) u91 91) u96 96),Z2411,(R (R (R Z3237 u31 31) u59 59) u191 191)⟩,⟨(R Z719 u110 110),Z1818,Z2649,Z3649⟩,⟨Z1038,Z2016,Z2802,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4111,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1331,(R u37 Z2281 37),(R u121 Z2980 121)⟩,⟨Z495,Z1712,Z2470,Z3307⟩,⟨(R u32 (R u15 Z787 15) 32),(R Z1869 u108 108),Z2681,Z3756⟩,⟨(R u21 Z1078 21),Z2042,Z2839,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4038,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1156 85),(R u57 Z2067 57),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z332,Z4131,Z332,Z332⟩,(R u85 Z1493 85),Z2344,Z3129⟩,⟨(R u76 Z593 76),Z1760,(R (R Z2567 u58 58) u178 178),Z3418⟩,⟨Z920,(R u37 Z1907 37),(R u37 (R u21 Z2716 21) 37),Z3907⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4083,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1202 32),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨⟨Z404,Z4147,Z404,Z404⟩,Z1525,Z2390,Z3199⟩,⟨(R Z669 u69 69),Z1797,(R (R Z2618 u59 59) u179 179),Z3545⟩,⟨(R Z983 u91 91),(R u37 Z1970 37),Z2776,Z3949⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4099,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1268 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨⟨Z465,Z4163,Z465,Z465⟩,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2420,Z3261⟩,⟨(R Z723 u110 110),(R (R Z1842 u44 44) u164 164),Z2655,Z3665⟩,⟨(R u85 Z1060 85),Z2020,Z2811,Z3989⟩⟩,⟨⟨⟨Z180,Z4115,Z180,Z180⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u37 Z2291 37),(R u121 Z3027 121)⟩,⟨(R u76 Z499 76),Z1727,(R (R Z2484 u108 108) u110 110),(R Z3316 u96 96)⟩,⟨(R u76 Z814 76),(R u37 Z1875 37),Z2685,Z3816⟩,⟨(R u21 Z1085 21),Z2046,Z2849,(R Z4020 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1166 85),(R u57 Z2080 57),Z2897⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4135,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u32 Z1504 32),Z2348,(R u121 Z3143 121)⟩,⟨(R u92 (R u76 Z603 76) 92),Z1770,Z2588,Z3489⟩,⟨Z927,(R u37 Z1913 37),(R u101 (R u85 Z2742 85) 101),Z3911⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4087,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1218,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u1 Z414 1),Z4151,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1543,(R u15 Z2395 15),(R Z3208 u110 110)⟩,⟨Z684,Z1801,Z2641,Z3602⟩,⟨(R u92 Z1020 92),(R u101 Z1987 101),Z2791,Z3953⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4103,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1296,(R Z2217 u108 108),(R u121 Z2945 121)⟩,⟨⟨Z478,Z4167,Z478,Z478⟩,(R u37 (R u1 Z1666 1) 37),Z2435,Z3292⟩,⟨(R (R (R u15 Z745 15) u31 31) u143 143),Z1848,Z2664,Z3689⟩,⟨(R u85 Z1065 85),Z2026,Z2815,Z3996⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4119,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u92 (R u76 Z1436 76) 92),(R u101 Z2322 101),(R u121 Z3039 121)⟩,⟨Z503,Z1735,Z2488,Z3321⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),Z2690,Z3824⟩,⟨(R u85 Z1108 85),Z2050,Z2855,(R Z4024 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
