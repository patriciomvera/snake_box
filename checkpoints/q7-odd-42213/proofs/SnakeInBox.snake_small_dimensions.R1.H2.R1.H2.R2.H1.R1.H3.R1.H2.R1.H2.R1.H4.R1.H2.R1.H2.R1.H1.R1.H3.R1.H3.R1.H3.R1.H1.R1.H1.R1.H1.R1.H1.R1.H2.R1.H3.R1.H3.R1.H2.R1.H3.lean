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
private def s2506472 : Store4 := (node (node (node (node (node (lf 57349) (lf 2039977) (lf 69825364418639) (lf 3195173)) (node (lf 9961593105863934074886) (lf 125908377247941) (lf 66527500738633) (lf 123155772080156)) (node (lf 6375612439) (lf 1679557) (lf 140203907735783) (lf 15033983072)) (node (lf 3288703013) (lf 14430134419) (lf 17114783959) (lf 16107044971))) (node (node (lf 2483101701) (lf 8389107757) (lf 6510329888) (lf 3227973)) (node (lf 12013723795) (lf 98531217785703672605851654) (lf 136905372803273) (lf 13423108168)) (node (lf 123705863938193) (lf 16040714439) (lf 62129722499121) (lf 116561655005256)) (node (lf 3154436111) (lf 999917328870719638) (lf 17114816699) (lf 3154436111))) (node (node (lf 4764917767) (lf 17047216302) (lf 486445941139456036) (lf 3178861)) (node (lf 12147990677) (lf 57729259987013) (lf 68727060930661) (lf 14228455508)) (node (lf 125906229469349) (lf 62127843385361) (lf 811091) (lf 131955623329876)) (node (lf 7583703085) (lf 16980336853) (lf 9445881521099733975230) (lf 7583703085))) (node (node (lf 110512261111943) (lf 46734412161093) (lf 131407277777095) (lf 116557896908816)) (node (lf 14429642899) (lf 12175328519692063703106) (lf 139104127590605) (lf 123157382692916)) (node (lf 15637815465) (lf 123709085524113) (lf 1859763) (lf 131956428636256)) (node (lf 12148170899) (lf 1135030266031079580) (lf 3187075) (lf 12148170899)))) (node (node (node (lf 9518817198302440767492) (lf 12819325083) (lf 123710025195735) (lf 3211559)) (node (lf 113261375774854) (lf 8412670172896167502018) (lf 128108608659657) (lf 15771861020)) (node (lf 1318945) (lf 15906480269) (lf 140203907735727) (lf 15436636262)) (node (lf 7315234853) (lf 5704925204) (lf 1153058410315284712) (lf 17046683755))) (node (node (lf 4630814725) (lf 68723570745373) (lf 15101206689) (lf 3293511)) (node (lf 46731190509587) (lf 113812943986823) (lf 9150634525732254580904) (lf 15302156388)) (node (lf 319523) (lf 8781650092566125265038) (lf 508966138500743216) (lf 126457259802696)) (node (lf 12819243183) (lf 9076798001593970114710) (lf 68727664902204) (lf 12819243183))) (node (node (lf 13355786375) (lf 393248) (lf 9003074085041039229092) (lf 3211631)) (node (lf 14295670933) (lf 468418346611163144) (lf 68727060930605) (lf 15436415078)) (node (lf 6641602578041397330052) (lf 132505178595529) (lf 2023669) (lf 125358687682646)) (node (lf 97318524493969) (lf 16980386005) (lf 141304359002361) (lf 97318524493969))) (node (node (lf 11342520453) (lf 55530236715013) (lf 9076843046387410583718) (lf 9664552976)) (node (lf 1237129) (lf 1695939) (lf 9298226494919463764140) (lf 15772057652)) (node (lf 10994736881380318609442) (lf 8265082710607389065360) (lf 16712114405) (lf 126459138850916)) (node (lf 32988906012708) (lf 53332690034775) (lf 3293443) (lf 32988906012708)))) (node (node (node (lf 1204359) (lf 4094124085) (lf 140202833862863) (lf 3244331)) (node (lf 7674638247921714299016) (lf 1630279) (lf 132506789404841) (lf 139648446742556)) (node (lf 6509830161) (lf 7449747535) (lf 140203773255855) (lf 16107044931)) (node (lf 15906250925) (lf 14295802005) (lf 8389615675) (lf 139654083887216))) (node (node (lf 13221601413) (lf 103915996946589) (lf 106993846205060452603936802) (lf 3244363)) (node (lf 46732801122309) (lf 127008023109831) (lf 909419) (lf 16107462768)) (node (lf 1466531) (lf 62128917192783) (lf 9445818464107210014896) (lf 138551887888456)) (node (lf 16040452263) (lf 1827035) (lf 9445872513900345131196) (lf 16040452263))) (node (node (lf 11208417415) (lf 581699) (lf 9003074085041038983332) (lf 3187075)) (node (lf 7822230220957683957892) (lf 1044949476249747652) (lf 110016382146554406048989228) (lf 16644374648)) (node (lf 6912532487) (lf 132505178595473) (lf 2056439) (lf 131955757547606)) (node (lf 132503030800529) (lf 16980385949) (lf 141304358969569) (lf 132503030800529))) (node (node (lf 13490069641) (lf 97926681079912863791333380) (lf 62129454243941) (lf 10940022812)) (node (lf 10404369013426366930962) (lf 1053962173398220994) (lf 62129856897071) (lf 139650057355316)) (node (lf 1925293) (lf 6107603027) (lf 16980549813) (lf 136354743648356)) (node (lf 9002857884217955877012) (lf 69825498701911) (lf 3211529) (lf 9002857884217955877012)))) (node (node (node (lf 1597587) (lf 4094074925) (lf 1144037465621479630) (lf 3211569)) (node (lf 5570207763) (lf 47833655336967) (lf 132506789388489) (lf 12080930868)) (node (lf 6509830173) (lf 14027448519) (lf 1974385) (lf 16912449603)) (node (lf 1433647) (lf 51682885648406) (lf 17114833147) (lf 1433647))) (node (node (lf 1543577607) (lf 1135011022429913244) (lf 59930162520101) (lf 3178833)) (node (lf 12147925139) (lf 8486430125394151096454) (lf 1958123) (lf 12080971828)) (node (lf 55528894275589) (lf 62128917192781) (lf 9445818463007429755056) (lf 125358553464916)) (node (lf 3288719377) (lf 16846151899) (lf 8523825246) (lf 3288719377))) (node (node (lf 1122313) (lf 1630403) (lf 495453140528414790) (lf 11275468816)) (node (lf 188423) (lf 1044949476249731208) (lf 132507057823949) (lf 13087703092)) (node (lf 783718705347707014) (lf 132506252353741) (lf 2056419) (lf 125359358771296)) (node (lf 3557187603) (lf 16980222109) (lf 141303956250849) (lf 3557187603))) (node (node (lf 112710479126669) (lf 112713432342661) (lf 62129454243913) (lf 13087506460)) (node (lf 88521223397517) (lf 7315497029) (lf 69826438291503) (lf 14228676692)) (node (lf 1532067) (lf 14430150867) (lf 17114800375) (lf 131956831289446)) (node (lf 311318) (lf 8523620447) (lf 3227925) (lf 311318))))) (node (node (node (node (lf 548869) (lf 16644473000) (lf 6376054863) (lf 3227941)) (node (lf 113809185431687) (lf 117111747289221) (lf 66528037642313) (lf 125354795368476)) (node (lf 17593931055118) (lf 13758931085) (lf 132507192058063) (lf 15301640259)) (node (lf 4094042157) (lf 14698569875) (lf 16577781975) (lf 16644923512))) (node (node (lf 4630585349) (lf 8389107741) (lf 53332622835744) (lf 3293509)) (node (lf 7748434236364146507923) (lf 98531217821735768159698950) (lf 132506789159081) (lf 14228414548)) (node (lf 15100813457) (lf 13893165199) (lf 508967238281003088) (lf 117661166649416)) (node (lf 7449468967) (lf 1108007568553951382) (lf 16846119099) (lf 7449468967))) (node (node (lf 4765048839) (lf 4094042145) (lf 468429893160960036) (lf 3244397)) (node (lf 14295474325) (lf 57729796874311) (lf 62129722662989) (lf 14362673238)) (node (lf 125905424130181) (lf 62128917192721) (lf 811059) (lf 138552693194836)) (node (lf 62125695672337) (lf 14698586269) (lf 9445881521099197104318) (lf 62125695672337))) (node (node (lf 9731907717) (lf 55530505183301) (lf 9076870068535266394310) (lf 117657408552976)) (node (lf 14429642887) (lf 1695949) (lf 139104127590573) (lf 125356405981236)) (node (lf 15637749897) (lf 132505178546321) (lf 1728691) (lf 136354475212896)) (node (lf 12550824083) (lf 1135026967093543068) (lf 3195139) (lf 12550824083)))) (node (node (node (lf 1106053) (lf 16845856923) (lf 140202833862875) (lf 3309863)) (node (lf 44533509398543) (lf 7822338331541218279556) (lf 128108608659625) (lf 131951865233436)) (node (lf 270365) (lf 1695823) (lf 132507191861423) (lf 876611)) (node (lf 7315365933) (lf 46734747664404) (lf 2056315) (lf 17047576702))) (node (node (lf 10000343173) (lf 103916399665309) (lf 1153045214564843680) (lf 3342663)) (node (lf 46732801122323) (lf 127008023060679) (lf 9150666052579047833768) (lf 15436374118)) (node (lf 811043) (lf 1712209) (lf 132507192107217) (lf 13422649416)) (node (lf 16040468655) (lf 1794139) (lf 8389607484) (lf 16040468655))) (node (node (lf 10134610055) (lf 4026925088) (lf 8707908163813707907236) (lf 3285391)) (node (lf 99516339626117) (lf 468418346611146760) (lf 68726792429645) (lf 1376363)) (node (lf 8412526040113556504708) (lf 114912858284177) (lf 2056437) (lf 126458199326806)) (node (lf 132503030849705) (lf 15101239453) (lf 141304359002353) (lf 132503030849705))) (node (node (lf 13490004101) (lf 55531042086981) (lf 9076870068535266164902) (lf 131951059927056)) (node (lf 1319061) (lf 1794255) (lf 1957999) (lf 131953475846196)) (node (lf 1433773) (lf 8855446076609906966672) (lf 16712114357) (lf 15301697636)) (node (lf 32988906012692) (lf 69825498701915) (lf 3326211) (lf 32988906012692)))) (node (node (node (lf 1335431) (lf 4094124061) (lf 140202699612375) (lf 3309867)) (node (lf 7674638256168252850312) (lf 47834058006599) (lf 136904835915977) (lf 1376291)) (node (lf 794657) (lf 6375989319) (lf 8855513644349823500462) (lf 16107724912)) (node (lf 12684992677) (lf 1098995421161226388) (lf 8523833435) (lf 138555109113976))) (node (node (lf 13221798021) (lf 139100905971885) (lf 15504023779) (lf 3260747)) (node (lf 10182836931262867980292) (lf 118211393151111) (lf 876643) (lf 16644333688)) (node (lf 1859747) (lf 53331750412305) (lf 8892402629997261095088) (lf 139651399532616)) (node (lf 16040583343) (lf 1794259) (lf 2089087) (lf 16040583343))) (node (node (lf 13355901063) (lf 680003) (lf 1892455) (lf 3219847)) (node (lf 1237015) (lf 936859236700815496) (lf 110016824881924623630434348) (lf 16912810108)) (node (lf 10847144907794593103878) (lf 123709085556937) (lf 2023651) (lf 136353804124246)) (node (lf 1466419) (lf 16980287693) (lf 141304358904033) (lf 1466419))) (node (node (lf 110512261177481) (lf 97926681115943859833552900) (lf 66527500755045) (lf 11275567132)) (node (lf 119857237680274) (lf 1679437) (lf 69826572574799) (lf 13422362691)) (node (lf 1433763) (lf 5704933395) (lf 16443547861) (lf 138553766936676)) (node (lf 409638) (lf 6510338135) (lf 3326217) (lf 409638)))) (node (node (node (lf 873787397950718084) (lf 4094074909) (lf 1843297) (lf 3244337)) (node (lf 10134659219) (lf 56629748359175) (lf 132506789388457) (lf 548899)) (node (lf 6509830161) (lf 14966989007) (lf 62129856946257) (lf 16913031292)) (node (lf 3288719399) (lf 47834259308566) (lf 16980599003) (lf 3288719399))) (node (node (lf 2617319431) (lf 1135011022027194524) (lf 59930430971973) (lf 3277139)) (node (lf 14295408787) (lf 8486466157489704943750) (lf 1925347) (lf 1376323)) (node (lf 10773132750418740527108) (lf 53331750395921) (lf 1007715) (lf 126458065109076)) (node (lf 7583703087) (lf 15101288661) (lf 8523726942) (lf 7583703087))) (node (node (lf 1188959098322862084) (lf 1728707) (lf 495453140528414758) (lf 98965710602256)) (node (lf 5838659591) (lf 630851) (lf 132507057823917) (lf 109963242962996)) (node (lf 1035923583015338118) (lf 123709085556881) (lf 2056403) (lf 126458870415456)) (node (lf 483379) (lf 1135030266031145164) (lf 1157564759124410592) (lf 483379))) (node (node (lf 918828892453707908) (lf 125908377215173) (lf 66527500755017) (lf 109961632350236)) (node (lf 10537312397) (lf 14027432133) (lf 69826438094895) (lf 14362001475)) (node (lf 1925307) (lf 14698586323) (lf 16712130791) (lf 136354877866086)) (node (lf 1482921) (lf 69825364451415) (lf 3326229) (lf 1482921))))) (node (node (node (node (lf 548871) (lf 549472143847866394) (lf 8523604055) (lf 3309861)) (node (lf 113811198713999) (lf 125907840311429) (lf 132506789404901) (lf 126454307012636)) (node (lf 51679194202126) (lf 1941709) (lf 132507192058031) (lf 15302418532)) (node (lf 7315267629) (lf 1744981) (lf 2039929) (lf 16912449643))) (node (node (lf 2483200005) (lf 68723570810925) (lf 6510215200) (lf 3211591)) (node (lf 1220629) (lf 118211393167559) (lf 9150666052579048063176) (lf 14362632278)) (node (lf 123156108116112) (lf 16040845519) (lf 508967238281003056) (lf 123158724870216)) (node (lf 495422350444249102) (lf 1108003719927611542) (lf 2072701) (lf 495422350444249102))) (node (node (lf 10134560903) (lf 491568) (lf 486445941139210276) (lf 3309933)) (node (lf 12147925125) (lf 468418346611163204) (lf 62129722662957) (lf 15033761888)) (node (lf 125905692565637) (lf 101553901283135817486237712) (lf 679987) (lf 139652204838996)) (node (lf 7583703057) (lf 16980336797) (lf 9445881518900173848766) (lf 7583703057))) (node (node (lf 92918464454789) (lf 55531042054213) (lf 9076870068535266394278) (lf 123154966773776)) (node (lf 1237141) (lf 1679555) (lf 8855504637150434525356) (lf 126455917625396)) (node (lf 8560081976655523119240) (lf 132506252353681) (lf 9224480056518695862450) (lf 138553498501216)) (node (lf 1482805) (lf 1135030265628426396) (lf 3227907) (lf 1482805)))) (node (node (node (lf 1335429) (lf 9224227824150620029082) (lf 123710025162959) (lf 3162411)) (node (lf 6493974569610265067656) (lf 8412634141899923931268) (lf 136905372803303) (lf 136349911810076)) (node (lf 6509830173) (lf 5436465223) (lf 140203773452495) (lf 1925187)) (node (lf 11879686309) (lf 5704810516) (lf 8523849851) (lf 136355548954736))) (node (node (lf 13221568645) (lf 139100906021045) (lf 1859683) (lf 3162443)) (node (lf 46731190509573) (lf 118210990497927) (lf 9150666052578913616040) (lf 1335403)) (node (lf 1351843) (lf 53331750412361) (lf 141303419347153) (lf 131954818023496)) (node (lf 12819226791) (lf 6376087635) (lf 8389492796) (lf 12819226791))) (node (node (lf 11208351879) (lf 1597507) (lf 9003056068993060733092) (lf 3342703)) (node (lf 117110136348821) (lf 114912455614661) (lf 68726792429613) (lf 1925288)) (node (lf 1368103) (lf 132506252353743) (lf 2007267) (lf 14362173526)) (node (lf 97318390276241) (lf 16980385997) (lf 141304359002337) (lf 97318390276241))) (node (node (lf 110512261111941) (lf 55531042021381) (lf 9076870067985174806694) (lf 136349106503696)) (node (lf 87970997764232) (lf 1925327) (lf 69826572574823) (lf 136351522422836)) (node (lf 1417379) (lf 1728595) (lf 16980549861) (lf 15772450916)) (node (lf 29140413874196) (lf 6510338139) (lf 3350935) (lf 29140413874196)))) (node (node (node (lf 1597575) (lf 8389107771) (lf 140202699579599) (lf 3326251)) (node (lf 7674638256168252833928) (lf 56630151028807) (lf 128108608430249) (lf 1376419)) (node (lf 2214830097) (lf 7449731143) (lf 9372026984762365821102) (lf 16643981379)) (node (lf 15906218149) (lf 1761367) (lf 8523833403) (lf 139654620758136))) (node (node (lf 7231862348606289805445) (lf 139100905971869) (lf 8634112179769926238370) (lf 3293515)) (node (lf 10182981046450943836164) (lf 127008023044231) (lf 1007723) (lf 16912769148)) (node (lf 1351717) (lf 53331750395977) (lf 9445818464107209818288) (lf 117661971955796)) (node (lf 16040452239) (lf 2056411) (lf 69827176546398) (lf 16040452239))) (node (node (lf 13356032135) (lf 811075) (lf 61029942616135) (lf 85771570872336)) (node (lf 188435) (lf 1044945627757707400) (lf 110016824868412175078228012) (lf 17047027838)) (node (lf 127005338443943) (lf 132505178579145) (lf 2023635) (lf 138552827412566)) (node (lf 434227) (lf 14295867549) (lf 141304224751857) (lf 434227))) (node (node (lf 13490266249) (lf 117111747322053) (lf 57731273498697) (lf 98966515908636)) (node (lf 119859250946194) (lf 5436448837) (lf 69826572574767) (lf 13423370312)) (node (lf 1532079) (lf 5839151123) (lf 16443547829) (lf 139653278580836)) (node (lf 409622) (lf 69825498701903) (lf 3211535) (lf 409622)))) (node (node (node (lf 1089541) (lf 8389107765) (lf 53332689952801) (lf 3350935)) (node (lf 12013707411) (lf 56630687883271) (lf 136904835899593) (lf 1335363)) (node (lf 10805813393) (lf 16040730831) (lf 62129856946225) (lf 17046683715)) (node (lf 3288719375) (lf 135804116066455) (lf 16980598971) (lf 3288719375))) (node (node (lf 4764803079) (lf 12819316910) (lf 59930162274341) (lf 3318163)) (node (lf 99516339626131) (lf 1646665) (lf 2056427) (lf 1597608)) (node (lf 10773348923200854310916) (lf 62128917192777) (lf 1007699) (lf 14227955796)) (node (lf 62125695688721) (lf 16980386011) (lf 9445881521099734106334) (lf 62125695688721))) (node (node (lf 11342520455) (lf 1859779) (lf 468430992672604198) (lf 9664225296)) (node (lf 712727) (lf 745549) (lf 139104396091597) (lf 116560312827956)) (node (lf 15637749927) (lf 132505178579089) (lf 2056371) (lf 15033262176)) (node (lf 417811) (lf 1008926177527169180) (lf 1157563659344281824) (lf 417811))) (node (node (lf 1171471) (lf 117111478853765) (lf 66528037642341) (lf 116558702215196)) (node (lf 6936696433977169445004) (lf 1712333) (lf 110620845065368920025317422) (lf 14362894422)) (node (lf 1053944579064430754) (lf 14295916691) (lf 16712130775) (lf 138553901154406)) (node (lf 16711590057) (lf 6376087639) (lf 3293467) (lf 16711590057))))) (node (node (node (node (lf 548883) (lf 12819341499) (lf 8523604047) (lf 3326245)) (node (lf 95667176464518) (lf 125908377182341) (lf 136904835916005) (lf 10469859356)) (node (lf 51679194169358) (lf 1679501) (lf 140203907735759) (lf 15435874371)) (node (lf 4094009381) (lf 5704925252) (lf 17249018089) (lf 16913358972))) (node (node (lf 4630683653) (lf 68723570810909) (lf 17248821457) (lf 3227975)) (node (lf 29139004465171) (lf 127007486189767) (lf 9150666052579048063144) (lf 15033720928)) (node (lf 303139) (lf 16040714383) (lf 508967238012370992) (lf 125357748158536)) (node (lf 11879702695) (lf 1108007568553853078) (lf 8389607532) (lf 11879702695))) (node (node (lf 11208302727) (lf 491552) (lf 9003074085041039229124) (lf 3342701)) (node (lf 14295408773) (lf 468414498119122952) (lf 68727060930637) (lf 15302197348)) (node (lf 125906229436549) (lf 123709085573321) (lf 67076786634802) (lf 123159664394326)) (node (lf 11216124826914795126800) (lf 15101239501) (lf 9408965512754617893054) (lf 11216124826914795126800))) (node (node (lf 110510650499205) (lf 46734143692805) (lf 8781695141208057757862) (lf 125353990062096)) (node (lf 1319063) (lf 1794253) (lf 9298240007368015970476) (lf 12080472116)) (node (lf 483373) (lf 8855446076609906966728) (lf 16980582645) (lf 139653010145376)) (node (lf 33538661720085) (lf 1826911) (lf 3252619) (lf 33538661720085)))) (node (node (node (lf 1597573) (lf 1548349) (lf 140202833862871) (lf 3195179)) (node (lf 7674566190327676371080) (lf 8412670172895966150788) (lf 132506789404873) (lf 138548935098396)) (node (lf 270353) (lf 6376005711) (lf 140203773452463) (lf 1597547)) (node (lf 11879686285) (lf 14295916693) (lf 8389615707) (lf 138554572243056))) (node (node (lf 10000375941) (lf 139100906021021) (lf 6913040483) (lf 3195211)) (node (lf 46732801187861) (lf 127007083520135) (lf 893035) (lf 1925283)) (node (lf 1368227) (lf 62127843434569) (lf 9445818464107210014928) (lf 136352864600136)) (node (lf 11745419407) (lf 6376087579) (lf 16980484285) (lf 11745419407))) (node (node (lf 13355835527) (lf 565315) (lf 9003074083391570215076) (lf 3252619)) (node (lf 117110136283269) (lf 128107132035271) (lf 110016824881924623630630988) (lf 16107503728)) (node (lf 6912598055) (lf 123709085573265) (lf 2007251) (lf 15772336214)) (node (lf 132503030833321) (lf 15101173917) (lf 141304358969585) (lf 132503030833321))) (node (node (lf 11342585993) (lf 97926090784102505085681668) (lf 1908841) (lf 138548129792016)) (node (lf 1269787) (lf 1794243) (lf 62129856897103) (lf 138550545711156)) (node (lf 1532077) (lf 5839167571) (lf 16980549845) (lf 131956697071716)) (node (lf 32988905898004) (lf 53332690001999) (lf 3178761) (lf 32988905898004)))) (node (node (node (lf 1335443) (lf 68723570860061) (lf 1008928926708973774) (lf 3178801)) (node (lf 1543675923) (lf 56630687899719) (lf 136905372803301) (lf 12080021539)) (node (lf 53328528777233) (lf 7449862223) (lf 9372022478413690945710) (lf 16644595832)) (node (lf 15906218125) (lf 51682885648454) (lf 8255135803) (lf 139654889193596))) (node (node (lf 1105927) (lf 139100905906333) (lf 1876069) (lf 3342667)) (node (lf 10537312403) (lf 7896134315035445444742) (lf 1941739) (lf 17046986878)) (node (lf 55528894341157) (lf 62127843418185) (lf 9445818464106941382832) (lf 123159530176596)) (node (lf 1450033) (lf 1794203) (lf 8523825262) (lf 1450033))) (node (node (lf 7305658333200028598407) (lf 1614019) (lf 61029808136231) (lf 10939924496)) (node (lf 5838659603) (lf 1044949476249747592) (lf 139104396091621) (lf 12080144436)) (node (lf 127004935774343) (lf 114912724066449) (lf 2023603) (lf 139652339056726)) (node (lf 3959857203) (lf 16980287645) (lf 141304224686305) (lf 3959857203))) (node (node (lf 86321394720901) (lf 125907840344261) (lf 66528037642343) (lf 10469531676)) (node (lf 1286173) (lf 7315529805) (lf 69826438291535) (lf 14227767363)) (node (lf 1925295) (lf 102157552558725185994768402) (lf 16443416757) (lf 15435915366)) (node (lf 3355754518) (lf 6510338127) (lf 3178773) (lf 3355754518)))) (node (node (node (lf 1409359877) (lf 4094009373) (lf 6510329936) (lf 3178821)) (node (lf 10403111059) (lf 98530627489893313900199942) (lf 128108474212521) (lf 1597603)) (node (lf 15100813469) (lf 14966972615) (lf 62129856716849) (lf 17047249022)) (node (lf 7449485359) (lf 1108007568553951430) (lf 17114816731) (lf 7449485359))) (node (node (lf 2617434119) (lf 17047216314) (lf 486445941139456068) (lf 3228003)) (node (lf 10537312389) (lf 44535120453701) (lf 1941613) (lf 13423149128)) (node (lf 125905692598437) (lf 53331750363153) (lf 1007667) (lf 15772319828)) (node (lf 3288702993) (lf 15101288605) (lf 9445881521099734106302) (lf 3288702993))) (node (node (lf 13490004103) (lf 1613893) (lf 135805726957799) (lf 13087408144)) (node (lf 5838659591) (lf 647235) (lf 132507057627309) (lf 117659824472116)) (node (lf 11879653541) (lf 132506252353737) (lf 1859795) (lf 15772418144)) (node (lf 12550840499) (lf 1135030266031145116) (lf 3162371) (lf 12550840499))) (node (node (lf 1140973575) (lf 125907571875973) (lf 62129454227529) (lf 117658213859356)) (node (lf 2214813719) (lf 15906513101) (lf 110621361578709332567638062) (lf 15033172035)) (node (lf 1417261) (lf 14698602707) (lf 17114783975) (lf 139653412798566)) (node (lf 2039989) (lf 8523604059) (lf 3178789) (lf 2039989))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe5a3ccc10b048d 0x16342dc479b852e 0x1e7e1b783988f3b 0x1e862d3853d070d) (w 0xe7a3d1c53d0b71 0x7da3d2c581082a 0x1e723d3c45d0a86 0x153422847a987f2)) (q (w 0x17fc09e444b8896 0x114600485df0bc2 0x16f23d5c4ed0b6d 0x7d23d6c5550ab6) (w 0x1ec62dc87af8a7e 0x7d23d9c5450731 0x1ede06e87b583aa 0xe8a3dcc36f0711))) (q (q (w 0x16342d547bb8b02 0x1efe06e839a8f7b 0x10141cc47c186de 0xe9a3e1c36f01ba) (w 0xa941d0c3a10aaa 0x9f41c943a7881a 0x1b8a067c0cf0f8b 0x1f1e37586ef09ae)) (q (w 0x18ba3e4c42f08b1 0x159c2c447cb8ca6 0x7ec0ff86d08f9b 0x1f4623b85268f9f) (w 0xe5a3e9c2ad00ad 0x150422147d58a82 0x1f6626b84468faf 0x11a23edc49f088d)))) (q (q (q (w 0xaac1d247dd8556 0x1f862c685b48fbf 0x16da3f1c36f0715 0x80437647e58b1a) (w 0x16c23f3c7cf0d72 0xab41d047e98b32 0x1fb623987588fd7 0x1fbe34682010ce5)) (q (w 0x1fc633a80c90cf9 0x7ca3f9c1d503d9 0x18f431a41a18342 0x1fd60b482e10c26) (w 0xe923fbc50902f9 0xab400d47f986da 0x5a42f686148ff7 0x1ff62a184428c2b))) (q (q (w 0x1fc406080c30db9 0x1ffe27685ba8fe3 0x200616a82fb05ad 0x1c5e35987170035) (w 0x1faa3fdc2590ff5 0x47c07648038812 0x201e10086d4900b 0xe2a404c5930b71)) (q (w 0x184c0b4480b8a8a 0x1b1410087628c27 0x203e1908516901b 0xc7c1d8830105e1) (w 0x13ac2dd48118856 0x20563d183989027 0x205e15882a70e45 0x75440cc21b03d5))))) (q (q (q (q (w 0x207611385aa9037 0x16e240fc1d503d5 0x8743de482187ce 0x17dc328860c9047) (w 0x1132412c0b502d2 0x168c2b2482784f6 0x20a619e84228b47 0x13f417087cb0c91)) (q (w 0x20ae08982488f97 0x16f2416c1d503e5 0x193c2f2482f8b32 0x20ce00486111063) (w 0x111c226819509cd 0x8b4119817c832b 0x244188630845b 0x7540f4423385c2))) (q (q (w 0x20d632786309063 0xe5a41bc53b0881 0x9941c3483987e2 0x20f608d84249077) (w 0x111a41fc25f070d 0x16742b2484189c2 0x150c0f9484383c6 0x8bc11b817c908b)) (q (w 0x211e0d78088846f 0x17aa424c3f90b71 0x150421f45eb8bda 0x111a425c3870bdb) (w 0x213e1c3884d84be 0x1592428c58d0b4d 0x2bc1c4459b8b36 0x2156132838c90a7)))) (q (q (q (w 0x215e0ea821d03d5 0xbc242cc33d0849 0x14dc298831909be 0x64429744df84b2) (w 0x874123485b8a6e 0x14bc42d84e890bb 0x21862d0817c90bf 0x22431c32b0849)) (q (w 0x169a2f2c5e70bca 0xdfc2d145e78982 0x1b6c13286e290cb 0x21a617c85a690cf) (w 0x5f2435c0a50719 0x20cc0b4486d82aa 0x21be19f84249067 0x5a2438c33d0589))) (q (q (w 0x14ec21f46118c22 0x18c631882e090e7 0x8c6118822b02f9 0xe1c43ac53d0b55) (w 0x21e60b7823c90ef 0x7b2421c3811085 0x138c224487b9016 0x21fe29f85b890fb)) (q (w 0x177e2f085df0011 0x21822f0c58d0bcd 0x147c2124861897a 0xdbc1cd48818492) (w 0x2216143844c9107 0x16aa443c5450735 0x7aa444c1eb0a7e 0xfc436a488b844e)))))) (q (q (q (q (q (w 0x1e41b3488d8d86 0x223e08e808d0126 0x23a448c5850fcd 0x1bc049489380c6) (w 0x225e1bc83a2912b 0x20b2449c0771125 0x226e4488899829a 0x8ea44ac1d11129)) (q (w 0x16a20b7c23902de 0x8ee2608239843a 0x203244ec4bf0891 0x424123480d8b0a) (w 0x14dc17f8530913f 0x228e206839e9143 0x22961bf8409073d 0x116a453c3810749))) (q (q (w 0xc8428a48a9885e 0x13dc27c87f49157 0x22be2a0845c915b 0x1162458c4050f39) (w 0x103421548b38a76 0x13042d448b5869a 0x22be457839a916f 0x22e60d6805102b1)) (q (w 0xe4a45dc4d70b61 0x11b425548bd8192 0x23062c1846c917f 0x230e2bb83791179) (w 0x11922f5c5eb0011 0x103c1d048c58afe 0x12142c18468918f 0x10cc46048c98866)))) (q (q (q (w 0x6460c8844e9197 0x1492466c40f0f75 0x88c3de48cf89da 0x234e1a0852891a3) (w 0xa5c46ac42f08b9 0xd7c24782d691af 0x236e219846291b3 0x218246ec2af11b1)) (q (w 0x237e2e285c10a12 0x9c417088350c41 0x170c2a885c4906b 0x13602688468b87) (w 0x145a2e2c12f1171 0x96415d45178972 0x144e25c85128577 0x10d215cc2590571))) (q (q (w 0x96415b443584ba 0xa2612b8288856f 0xa2a147c257051d 0x95c146428b84ae) (w 0x5660978158851b 0x14520adc12f02b5 0x12dc27245158972 0x139e25b84e689cb)) (q (w 0x52225bc4b709d1 0x4b40a54149825a 0x13a625c880e8297 0x133a407c4b91155) (w 0x12bc26a44cf895e 0x134e25784d289ab 0x54a268c4af09a1 0x94c1bb41538252))))) (q (q (q (q (w 0x9ce127827286ef 0xa7a138c24f04e1 0x944151429f84a2 0xa8612882a08547) (w 0x13fa09dc1270275 0x93c13744ff8962 0x13f625884fc84df 0x4f2218c4b30861)) (q (w 0x15cc413413d824e 0x211e2b6887c904f 0x221243ec11d1125 0x15dc45e48858ae6) (w 0x22ae23a88d69127 0x204245cc0dd03f1 0x5c426f481184ae 0x137e25888ac82e3))) (q (q (w 0x22093c12708a1 0x178c00444518bd2 0x178e30681688013 0xb820b4c60f02d1) (w 0x18bc17045e98c5a 0x183e31982e08c1b 0xb82316c63505c1 0x18ec1bb42e18c6e)) (q (w 0x10c631f843086ef 0x17a22f1c6510bc5 0x194c30045e98ca2 0x2632980088c03) (w 0x18320b4c65302d1 0x193c2fc460d8ca6 0x180e32786028bf3 0x189a310c64f0c41)))) (q (q (q (w 0x193c21846278c9e 0x183e325860e8863 0x188a2fec63d0bf9 0x18f431446238c7a) (w 0x114631e84508c53 0x181a316c63d0c59 0x18742f946078c3a 0x17ee30e85fa8be7)) (q (w 0x6a174c2e90035 0x95c00d425b84b6 0x1876387801a84af 0x6a126c24d0035) (w 0x97400d425984b2 0xb96172801a84bb 0x6a177c2ef0035 0x1c1400d462f8d7a))) (q (q (w 0x18d637a801a8c67 0x6a31bc6f90035 0x1c7c00d463b8e36 0x18fe389801a8c7b) (w 0x6a325c6fd0035 0x1c0400d464f8e12 0x194e36c801a8ca3 0x6a32fc65f0035)) (q (w 0x64178401b8cf2 0x19e634f82f08033 0xbc2007c00f05e1 0x1abc33c4015802a) (w 0x10d6099843485e3 0x93230ec6ad0c39 0x4cc12e424d8d3a 0x4ae095843084bb))))))) (q (q (q (q (q (q (w 0x18ca218c6950c5d 0x1a8431a462f8d52 0x18d635186368c67 0x18f231bc6b50c75) (w 0x1ac431f463b8d6e 0x18fe352864a8c7b 0x1942325c6ab0c9d 0x1a64329464f8d4e)) (q (w 0x194e32b865e8ca3 0x113a00dc6710035 0xe4c2af85ad097e 0x1ff40f446578ae6) (w 0x19e602f88dc8cbf 0x1a7e10d821d0d1d 0x7660ec81d71065 0xd7c24c827b05b1))) (q (q (w 0x5400c87168d5f 0xb6235ec783001e 0x1b6624c835f04fe 0x7d237ac21b0495) (w 0x104400a46f981ba 0x128c16b46fd8816 0xbe43fa470186be 0x110422184af030a)) (q (w 0x17040d9823c8e0b 0x1b92384c599105e 0x922387c6eb09da 0x11f43714713838a) (w 0x11f43c8471b8dd6 0x12043ba471f8eea 0x120c39347838e66 0x11f43bc47fd88fa)))) (q (q (q (w 0x88c33a483388e6 0x120437148ad843a 0x120439848bd8db6 0x88c3cc48d78ee6) (w 0x234e24188d291bb 0x16da470c21b0f31 0x14ec2d348e389d6 0xdc411948e58882)) (q (w 0xcf4165423386e6 0x23a640581ea91cf 0x2022475c5990b81 0xce417048ed87d6) (w 0xfb421048ef8662 0x18b432284d491e3 0x23d60ee81f491e7 0x23aa47bc3eb0841))) (q (q (w 0xc1427248f98b02 0x23f61fc85ba91f7 0x1ec247fc2a905a5 0xe94480c3e701a6) (w 0xa943d24903873e 0x10bc2768458920b 0x242603b8094920f 0x18ea485c53f03e5)) (q (w 0x24363c5800f002a 0x148a19cc3390849 0x130421f490f89da 0x244e2c688b69223) (w 0x169a48ac4c111c9 0x76c2a34917896a 0x246e2c885aa9233 0x33a48ec5810b8d))))) (q (q (q (q (w 0x67c2db40cf8aee 0x94c1278386923f 0x248e0cf85ba9243 0x24962f4864109a5) (w 0x249e257818505ee 0x247a492c4af1249 0x185a485c19b1216 0x17a431c46178bc6)) (q (w 0xaac1cf4345868a 0x61426946398b06 0x24ae2e5882e9253 0x245a496c19b03f1) (w 0x60c2d64917895e 0x132c135884a925f 0x246e10a891a9263 0x22a2499c04108b9))) (q (q (w 0x1162454c19f0336 0x24ca49ac313062e 0x179430d4933807e 0x24e617b8928926f) (w 0x10fa49dc5010a6d 0x1854323493d885e 0x16d2494c4af1252 0x16e249fc4b50962)) (q (w 0xaac23149418b2a 0x2516280848f1287 0x16a24a3c20f048d 0x151a4a4c4cd0306) (w 0x21cc2d444398872 0x253601982569297 0x25224a7c215048d 0x18ba4a4c4cd106e)))) (q (q (q (w 0x25460078019002a 0x11aa497c185125d 0x1e724a9c5810a02 0x4b44a6495587ce) (w 0x255e1f383a0929b 0xbdc425495981a6 0xa444ab495b85ea 0x12bc259843e92af)) (q (w 0x257e2ca85b692bb 0x25861c9830107c1 0x9624b1c507105d 0xbdc3d049658032) (w 0x1914268496785ea 0x193427e49698c5a 0x25b6313863092d7 0x6400780150c7d))) (q (q (w 0x157c231496f8e9e 0x123c15585010752 0x17142ac85c692e3 0x14044a9897108c6) (w 0x1fd24a9c2ab0b06 0xdc41c349719282 0xf641e286bc92e7 0x254e247895292eb)) (q (w 0x18e24bbc1db03e9 0xaac16b463986f2 0xa324bdc48f12f3 0x10824bec3930602) (w 0x3c146497f87f2 0x260e1c983011303 0x26161fa83eb0c59 0x261e281881708d5)))))) (q (q (q (q (q (w 0x24363c580191219 0xd9a4c4c5c90fd1 0x157c234498b8632 0x1304425498d8752) (w 0xa941568964931f 0x264613c82d892cb 0xb524c9c2210495 0xbc24cac801051e)) (q (w 0x97412c81310b36 0x118c0d88158932f 0x20041b541b188d2 0xc6c16b499985ae) (w 0x12ec21a49999332 0xb5c01682d0886b 0xa3e14782d08977 0x20bc289c1b30a25))) (q (q (w 0xc144c448f991f2 0x9e41ab82d29337 0x16343d5406780ce 0x26761c0825a84f3) (w 0x171a4cfc50710bd 0xc4c21149a1847a 0x181c09d49a3858a 0x268e19689a2934b)) (q (w 0x9220dcc1b90491 0x22a412449a7925a 0x98c265843e9153 0x26a649086f684c7) (w 0x108a14ac2950589 0x10c14f4935926a 0x9c43118644853f 0x62c013862389a2)))) (q (q (q (w 0x9ac3d049ab8712 0x163c2d549ad8996 0x185e30b81c6935f 0x7ca4d8c05902c9) (w 0x5440fb49b3829e 0xc441868458936b 0xb1249ac9350623 0x192427f49b78522)) (q (w 0x93c16286f29373 0xfdc21149bb84a2 0x26fe25f85ac937b 0x4ea4e0c413073d) (w 0x16044a249c38312 0x15e444d8464928b 0x118419082b89137 0x3d604f80f488c3))) (q (q (w 0xb9e1f282e707bd 0x10aa1efc1190841 0x13b43f043e5868e 0x8fc0ba8240938b) (w 0xc1c07d807a82eb 0x23c049818f005e 0x23e260894a805f 0x112a07dc265058d)) (q (w 0x874047418f897e 0x1b1c23e86ce811f 0x90602f825a847f 0x23ba4e3c3f90ffd) (w 0x4ec21288f10c0e 0x3743cf49c984da 0x1afc23d86c89397 0x177c30f8270939b))))) (q (q (q (q (w 0x273e23b86ce84e3 0xfcc20f49d18d92 0x275624186ce93a7 0x275e05b80bf0861) (w 0xe924ecc4330891 0x62449249db86f2 0x110a4efc44313bb 0xd7c29c49e184ca)) (q (w 0x10bc238844093c7 0x884497824a93cb 0x27a610086ba93cf 0x27ae12982510f7d) (w 0x7542a349ed8df6 0x944241887093df 0x4641234871849e 0x10fa4f9c21b13e3))) (q (q (w 0x12fc26b87030902 0x1aea4fac255049e 0x1ed24fbc6d703f6 0x27ee1d189f981a6) (w 0x14344fec2a708c5 0x86c4fb49ff8afe 0x280612383d70cee 0x280e2bf85010b79)) (q (w 0x464497819b1049 0x91c12281eb0b22 0x75410e882d0a8e 0xc385869b04a6) (w 0x19da003c255000e 0x24c0b480f90426 0x20403785f50122 0x108c195808b0cba)))) (q (q (q (w 0x14385869b05be 0x1f41238183036e 0x9240778105033a 0x260203ec6bb0226) (w 0x17742838283050e 0x17042e388c3019e 0x93410582090dae 0x1c6404f80f5043a)) (q (w 0x1c341bc8a010f76 0x44c12385810b0a 0xfe438e89a90dfe 0x1bec37f807d07ce) (w 0x3ca040c3b713d6 0x1d435d408b823e 0x94c128839a8127 0x64007824c813f))) (q (q (w 0x3ce057881881df 0x9fc16940f983aa 0x1c6446e8676820b 0x248437b83c90796) (w 0xe92040c081033b 0x9ec32b42098b06 0xa0e2c187de8417 0x6c216fc27b0725)) (q (w 0x12ec14745f58912 0x2044f48714851f 0x195e1a7842a8103 0x19761d1831f0749) (w 0x16223efc8210745 0xc041c948218af6 0x248610e81e8904b 0x217230cc619038d)))))))) (q (q (q (q (q (q (q (w 0x44c210492f8226 0xaac24988009303 0x281627584589403 0x281e2bd848d0b11) (w 0xe8a243c4871041 0xe82410c39f00a6 0xdfc00a4a098566 0x20041d283a10636)) (q (w 0x11c028857d05ae 0x15f42ec8588808f 0x283602883a49417 0x17062de85130b81) (w 0xb7a507c3f10f39 0xfe403e42df8ae6 0xe2c05280ec9423 0x2846508871c9427))) (q (q (w 0x284e12782531425 0xde43dd83e700f9 0x1bec50889a901c6 0x1aea03ec08113d6) (w 0xabc16a49eb80ba 0x1f41e486fe9423 0x27c37d49a99352 0x207a04fc0d301c6)) (q (w 0x32406186d7115a 0x3b450980a50dee 0x44045809f13d6 0x2044d48719076e) (w 0xb4a03ec07d0dfe 0x1aea040c35304ee 0x128c35d408b8936 0x7841c080a29353)))) (q (q (q (w 0x52051c0e10172 0x3ba0f0c3a71006 0x45412540ef802a 0x3be38680ee9007) (w 0x2822386c1a90a69 0x1ac36c49eb81c6 0xab404081e08db3 0x1aea040c05f01c6)) (q (w 0xdf416f41e1893e 0x2826219844c86fb 0xb1a509c05901d9 0x22ea50ac24f04a2) (w 0x1ac16948bb8ada 0x160c155846a942f 0x7141a085269433 0x286e1bf88208683))) (q (q (w 0x11a250ec3810505 0xaac2be81b1008e 0xf9c2dd40478926 0x288606981f4943f) (w 0xd761ae80790129 0x288e2cc82351175 0x185e385869b0c2d 0x241c38385831205)) (q (w 0x1c74152825108fa 0x1bfc43886f3120a 0x1a6e4f48715033a 0xba402f81e105a9) (w 0x9ec16f80c70176 0x1bcc152869b0e06 0x67437f869d10e2 0x7861bc89e90e2a))))) (q (q (q (q (w 0xd2424c827b05a1 0x4d4225469b854a 0x2943f9808b0e0f 0xde446183930dae) (w 0x21c628585308e17 0x240e0ce89f30dfd 0x27c1d083e707bd 0x240c36b80a305d2)) (q (w 0x67437f807d0d3a 0x1b5c08c86f4813f 0x93429980a3036e 0x27c15983210632) (w 0x135c38582870116 0x15bc0ce86ff00fa 0x78438883d70cee 0x1f61e983c101de))) (q (q (w 0x14cc0db81190491 0xc8418c86f313ea 0x1c540ce86ff054a 0x16a045c71113d2) (w 0xcfc26986470be6 0x285422189bb0312 0xc15e8481087e 0xb6c12a824f000a)) (q (w 0x27a438a819d0dfe 0xd2404982d68007 0x169404580030de6 0xc37940058e22) (w 0x1f438180051352 0x3bc2d281e10e22 0xf5c33b83d30782 0x1615382d68007)))) (q (q (q (w 0xb4a001c00313d9 0x38c1d0805f0636 0x67400386fe80fb 0x27dc0018719070a) (w 0x1e15c839e8007 0x94c00183870ded 0x28840764003849e 0x24e0a681f28117)) (q (w 0x83c04fc113048d 0x6761bf83a281df 0xdf20f0c35f05b1 0x15b43ec42b38176) (w 0xdf603a82d885b7 0x267a2f9c41112c5 0x19de2e982e3069a 0x5400780190c69))) (q (q (w 0x31431a46f38e7e 0xad44ce40b98172 0x3162c183a10746 0x1bd605b80bf0c69) (w 0x11aa37bc57f08c5 0x17aa381c5010afe 0x52385c0ab0162 0x1de2388c34706a6)) (q (w 0x7aa38ac47b0906 0xdfc4e041d983b2 0x163440e47198b02 0x207608884228fb3) (w 0x6242d64903867e 0xe6a112c22503d2 0x258e06f81f70086 0x91a4cec30d0541)))))) (q (q (q (q (q (w 0x7ec349499f8446 0x26a61bc82de8d27 0x250a4ddc3431079 0xbe416249438866) (w 0xdde30783769383 0x183e2c683f10b69 0x27a62328321056d 0x226a4f6c2ff088d)) (q (w 0x1d4076489b8a02 0xf9c195842293eb 0x1236246889a93ef 0x20b244dc29105a9) (w 0x4a634986970252 0xa2a349c0e11439 0xd9421546978066 0x9540954a158246))) (q (q (w 0x9562b389888257 0x2e249cc5211271 0x11cc46a40b98192 0x26262e58a2291ab) (w 0x249a483c471120d 0x43c0dc45218a42 0xbb617686768373 0x23e233bc4af11e5)) (q (w 0x11f448848f38b02 0x24460c0894891f3 0x11aa493c1c11325 0x229a233c4670aa6) (w 0x4e40f6446b8136 0x9c60948270914f 0x1a5a4a4c5cd105d 0x185c49b46978602)))) (q (q (q (w 0x116a30bc129038e 0x1162422c19f108a 0x264e2178937852e 0x28523b6c76d12a1) (w 0x2c0684951881e 0xa5c1cd40118022 0x16041bf83a881a3 0x21a64348386943b)) (q (w 0x4a42ef85f70165 0x45e08b84249447 0xfcc3ab4a25867e 0x12043964a2787f2) (w 0x2052514c7fd0ede 0x22da40ac0dd080a 0x44432a4837906e 0x6242694a2b821a))) (q (q (w 0x28b62a08443087e 0x28be06b80df1445 0x28c60cd81a30a4d 0x148c29381850ced) (w 0x14402a83a08cef 0x11402483a09467 0xbe426287f48093 0x28d609484430882)) (q (w 0x28de2c182ab1149 0xa8251cc7af0b6d 0x12041624a3b8c56 0x15f42ea87cc947b) (w 0x137e09484de8f9b 0x177a382c1290e09 0x4a400445df8252 0x8ce09482328013))))) (q (q (q (q (w 0x17922f5c1290bd5 0x4a422845e58252 0x184e094861288a3 0x184230ac1290c29) (w 0x4a42f146118252 0x5a609481688bc7 0x1fd24b8c12912e1 0x4a449447f58252)) (q (w 0x76609481d89253 0x1c5a094c1290e15 0x54a385c0b7017e 0x1062305c4510c16) (w 0x12244a14a3f8762 0x290622886129287 0x290e1a281bf0fe9 0x149a302c4510c09))) (q (q (w 0xfc42dd4a45867a 0x3c00a864e948f 0x14ba524c75f0032 0xb82525c4dd06aa) (w 0xbf41694a4d8bd6 0x9d4412802b149f 0x21b6097886c94a3 0x294e071804901d9)) (q (w 0x38c51980490fa5 0x31415c83a08fa7 0x7ac01281269467 0x4dc0f4412783d2) (w 0x55c15a846894ab 0x25c5114a578b06 0xfbc1f4863094b3 0x13f60cf84fc94b7)))) (q (q (q (w 0x293252ec0af1111 0x97c4db4a5f84c2 0x298605287f2936f 0x118a531c48508c9) (w 0xa82532c46500aa 0x1fd2150c6310c4e 0x17ac51d4a678992 0x29a6052881e9477)) (q (w 0x962535c10b0491 0x47407680bf016e 0x29be43f81f294db 0x1ba2538c1131051) (w 0x79c1c64a738f6e 0x12f420785c694eb 0x62c2204a778972 0x8741224187830e))) (q (q (w 0x84410c861494f3 0x29f63d1879a94f7 0x112253fc07105ad 0x8843fa4a818ae6) (w 0xa7406f88ae9507 0x4ec3018610915f 0x2a162c785a68c07 0x5ec0bb823d14ed)) (q (w 0x1545064a778b02 0x2a1e30a864c941b 0x16a2544c13503d1 0xfc420f4a8b8b1a) (w 0x2a3e2c787f4951b 0x2a4626284c30fe9 0xe2a549c04f0571 0x270c21f4a9584ca))))))) (q (q (q (q (q (q (w 0x9944b949c38886 0x9404b8a40952f 0x2a6e2f186409533 0x1a2254ec3350849) (w 0x1644547468987a2 0x2a7e0e08244951f 0x6ec3fa4aa18442 0x2a9602185ea9547)) (q (w 0xb12304c1690c11 0x54a553c30f0626 0x22cc3d541538c12 0x22ce08a82468c13) (w 0x21a2366c1fb0d99 0x3cc3444aa986de 0x1e1c0ea83c90e7e 0x208c3af86cd0dd2))) (q (q (w 0x29ca344c6cd0dd2 0x29dc3a746cd8d9a 0x1d7c344878b0d9a 0x1ba629d845a8d13) (w 0xfcc06e87b30df1 0x1d7e06f85e48e7f 0x1a223c3c151115d 0x108434447b38226)) (q (w 0x9943eb47b38f66 0x12e425e891c8faf 0x1ecc1f386cd0e9e 0x5dc11e83f90f16) (w 0x5de3d9868902f6 0x149a0bdc0b10bc9 0x23aa25cc317061e 0x9ac1c344bd8b9a)))) (q (q (q (w 0xe5c18a87e08d13 0x26741cb44018802 0x1d3e2c885a88d9b 0x17d23c5c5230f01) (w 0x1b2436a84330afe 0x20d401b829d07f6 0x1b2c35d86bf04e2 0xde18982910d8e)) (q (w 0x7ba14ec2f50849 0xb422fac219026e 0x14e23d9c48f06be 0x119a3f0c4d70932) (w 0xa4c52648139026 0x123c381429384ce 0xd7c24c82d0915f 0x140421986f6923b))) (q (q (w 0xf4433d499d890a 0x12642254a4d8e4a 0x3fc1024a7389ae 0x98414c829294ef) (w 0x20bc10387f68527 0x4b40c9855311be 0x15b424c8a73088e 0x5dc2cc88bb09ae)) (q (w 0x36e06d839a8327 0x298a3fbc0d70735 0x237e2bf84330a02 0x298e37085d70dd5) (w 0x23d2539c485088d 0xa4c51d4aab81ae 0x138c0a44293804e 0x29ce2198a7289c7))))) (q (q (q (q (w 0x1b943e386eb0ada 0x5dc0be4aad8dc6 0x20460bb881082fb 0x8c211bc177046d) (w 0x5dc0ca423182ee 0x217e0bb885e832b 0x3a116c1770459 0x5dc00a400f82ee)) (q (w 0x660bb8018802b 0x260a37ec1770df9 0x5dc4b2498382ee 0x2060bb808092cb) (w 0x1c42023c177008d 0x5dc436471182ee 0x46414e82e082ef 0x9c0018a230bd6))) (q (q (w 0x1ac446f86aa853b 0x21b609786a90d6e 0x194248cc5911231 0xc5174aaf801e) (w 0x2ace28086f69563 0xb4255ac0190c6d 0x7544b14ab7892a 0x1d425181e09573)) (q (w 0x2af600a8aae9577 0x136c2244abf8032 0x112a560c49b027e 0x2b0e24d813f09b6) (w 0x2b1600780190861 0x2b1e2ab81df0e11 0x9242f280df1259 0x2aac059492d9556)))) (q (q (q (w 0x2b2e10e85ac9593 0x2b22566c53f03d1 0x17ee17088dd0bf6 0x2aac511804303f1) (w 0x26bc1118a2f0736 0x2a941cd45fb8bf6 0xb8406e88b91556 0x2aa429f86f8954b)) (q (w 0x17ee20185fa959f 0xe1c01381e50006 0x2b4656787b906de 0x1b4a504c48b1411) (w 0x2b465688ad383f6 0x2ad600780151569 0x8940f4843d024d 0x2ae40ea8acb043a))) (q (q (w 0xdbc1c383890156 0xe1c01380030bf6 0x17ee567836f0712 0x49c567c1810489) (w 0x8643094ad583d2 0x1edc3774ad78422 0x19ca2fdcad10bf6 0x2b342d54ad18446)) (q (w 0x1c0256cc43d159b 0x604382470180ea 0x76c3fa81870496 0x24b414e89630a86) (w 0x79456481190152 0xfa41f787b9004e 0xe1c1358a5b0bf2 0xa72382c00306de)))))) (q (q (q (q (q (w 0xe6c55581f90086 0xfbc00181e5145e 0xdbc1c3802707d2 0xa641cd492d8f72) (w 0xa7417a80df106a 0x24b408c80a9084a 0xfa41f7800303ca 0x1ee41b78387004e)) (q (w 0xff4552429d8e0a 0xc1b783e98806 0x110a1f7c26b04da 0xfbc1c343fd885e) (w 0x36c13843ef86de 0xd842154037806e 0x14a40e286590246 0x1b3c01b82f505f2))) (q (q (w 0xc1f386bf0326 0xde2e686c704be 0x148c29381c109a9 0x190c2bf894909d6) (w 0xa6414b85e50d92 0x1b3c3e085a5057e 0x1e6206dc2610006 0xdc06d88bb041e)) (q (w 0x17341e886730152 0x1b5436286c70b32 0x7ec01383e706de 0xa741f78389070e) (w 0xe6a01bc5fb06de 0xfa2054c0d31136 0x1edc1b786e304d6 0xe241c380270006)))) (q (q (q (w 0x1b6a06dc36f006e 0x9843758291123a 0x3741f487130736 0xc08481230cb6) (w 0xe241c3802704be 0xfcc37080db06de 0x2a44fa4193806e 0xfa2054c075093e)) (q (w 0x64c05486db04c2 0x97c05280030d72 0xdc1c48387004e 0xde3db80db06de) (w 0x278a054c7b70de1 0x1c4c32a40db8946 0x64e084811f0246 0xa662ba81411411))) (q (q (w 0xe2a14ec7990ce5 0x73c0be43e984ce 0x128c16a43ef8396 0x13560d5822c8807) (w 0xd5452585b10a72 0x272a26ec57109ba 0x5400d4037806e 0x22ba2fdc00f0032)) (q (w 0x1bc07646439132 0x226e0db82488e0b 0x2952496c25f1575 0x48c32a49638432) (w 0x545624a2f823e 0x2a960dd824894ab 0x2aee09a84bf0881 0x1b8c3e3849b0a61))))) (q (q (q (q (w 0x99c52f4ac58dd6 0x2b2611881f094bf 0xda56dc4f50b6d 0x7ec3734037902a) (w 0x27ba56ec0370d96 0xdc25984b506de 0x27a4234403795ba 0x2b76407846493d3)) (q (w 0x1192423c13f108d 0xefc35e45058a0a 0x21be08d886e95bf 0x2b8626b849b0891) (w 0x952439c8730bcd 0x119212ac99b09ca 0x116a272c5b709d6 0x2b8e278899b829e))) (q (q (w 0x196a533c4c714cd 0xf3c00c4ae58246 0x14ec51a4ae7877e 0x2ba61b78386946b) (w 0x15e62bc85d10b11 0x25222c4c1430515 0x2b7a575c50d0afe 0x2b9c55e4adf879e)) (q (w 0x14245624abd877e 0x1a64117823707de 0x2afa117c5190b4a 0x244a576c3bd079a) (w 0xa441cb4913843a 0x63e12f818e95df 0x127c0a1827f0895 0x2bce01488e895e3)))) (q (q (q (w 0x5f2366c6cd083d 0xb2a0e4c1cd0392 0x146c3e44af580b6 0x2be6057869095ef) (w 0x2b860968ae10d61 0x16642df832511d5 0x297e1278a5e91d7 0x16e427a84f31469)) (q (w 0x113251ac9410b76 0x138e2b6844709c6 0xe2436681290c55 0x11f43ac46cd86de) (w 0x143c2324afb8ec2 0xa4e18a82928a1f 0x282613f81431411 0x2bf61ca8a271395))) (q (q (w 0x135c45d8559109d 0x2b742344aff8ada 0x1f861af87e095bb 0x6400780150c65) (w 0x2c0e23986c89603 0x1da24f7c9ef0dcd 0x143a582c76f08ee 0x143e2bf817d02ee)) (q (w 0x27f2420c2771081 0xa5c3e049fd8a06 0x12144ec4b078d92 0x2c262288ad693b3) (w 0x2b5a585c7b70d71 0x30c37a4b0d8376 0x28762098a1c8deb 0x121a4a1c5831285))))))))) (q (q (q (q (q (q (q (q (w 0x17342f944878ad2 0x25462e989508be7 0x1f82570c13315c1 0x123c4fe47e18bae) (w 0x8ce129823293fb 0x288a494c1851251 0x11dc4674a238006 0x9c61278270919f)) (q (w 0x29624c6c5831319 0x16945564a598006 0x28ee1288a3a955b 0x20d212ac56704a9) (w 0x944150424f849e 0x20d62578a668543 0x2112533c4af1521 0x172c1174845829e))) (q (q (w 0x2a462b68ae0845f 0x29724c9c4751325 0x8d41174a5d844e 0x2b860ff8b0a845f) (w 0x2b82302c6050275 0x15e436a4ae18402 0x2b843db86ec8af3 0xd4c1a3800e95c3)) (q (w 0x1f3e3e78ae09617 0xf9226ac4d50a5d 0x6b446f4ae18822 0x6a41d885c2835b) (w 0x126426e853107ba 0x8b4284898909ae 0x6a62e585991176 0x1a121eecaf90de1)))) (q (q (q (w 0x175450344dd815e 0x1bf400c8aae95f3 0x1b1a37ec4110816 0x12043634aaf9606) (w 0x275435f4b038d7e 0xe6402086cc93ab 0xf9c4e546cd86de 0x16642e58a031397)) (q (w 0x2c3e3e78037155e 0x2c3e58787c30da9 0x11bc1b78433109d 0x213e26b856d006e) (w 0x11542dd4b11961e 0x8b4284852e9627 0x172c0d488bb06be 0x1ee20d4c4d70b32))) (q (q (w 0x23b42dd83870526 0x20e4020893f01ae 0x2c4c1b783f10732 0xdc1b783f11072) (w 0x135457f42938006 0x1b142eb835f0fc2 0x80c0d486d50526 0x2c3c26b8b11139a)) (q (w 0x11bc2c2836f070a 0x13563e780370d2a 0x2bbe1f38aef0ded 0xa44234814d1171) (w 0x37401b846f1106 0x10cc36a88b98afe 0x135411f89cf0d92 0x13563e187cf006e))))) (q (q (q (q (w 0xdc22a86cd0dc9 0xabc12c425184a2 0x12043668396939f 0x1dd438e86f1144e) (w 0x1d9c01b836f072a 0xfbc0b8850e8d9b 0x14045778a0282e3 0xdbc36685990b96)) (q (w 0x1f3c229803708de 0x9c1858a3a8a1f 0xe1c20b80970582 0xe5c02083b10712) (w 0x172c50183e70732 0xe5428785590d9a 0x1f3c229803706de 0xf761e883dc8583))) (q (q (w 0x1e0c1ee892d0fc5 0xf763e784d5006e 0x1c0c0a6882d15d9 0x17cc1f383970522) (w 0xf742cc8a030afe 0x11bc1b782c10bae 0x11cc3bf42c1806e 0x11cc37243dd8eea)) (q (w 0x1fb43ad44178dc6 0xb043db84168a1f 0xb063e187cf006e 0x2c458446cd909e) (w 0x6dc43185388e07 0x19d408c871d8496 0x172c3f4822f041e 0x11bc3db86f10dc2)))) (q (q (q (w 0x135c2b68437006e 0x942117c4d50582 0x20e44e985bb0586 0x94601b836f07e2) (w 0x10142dd8455072d 0xdc1b782510eb6 0x2b52117c22f0d9a 0x2bfc10781d51572)) (q (w 0xdbc00187b90156 0xb0421b803708de 0x1c02128c22f0bae 0x14bc57682c38642) (w 0x1b9423d86db06be 0x1b3411785d704a2 0xdc23782c109ae 0x13540fd84d50f9e))) (q (q (w 0x9460fd84d4845f 0xb0624084730e51 0xb04393847b0ed1 0x1adc28088c48583) (w 0x97222ac12f0266 0x1b3600a8019001e 0x1c6a393c8331609 0x1f3c11780370f6e)) (q (w 0x1b9226ac4d503f6 0x49a3f1c6eb08ee 0x1f8a3f4c1670422 0x22e437847ed8f6e) (w 0x135421987b70f86 0x1f3c11780370fda 0x11dc394422f84a2 0x4e40ec42518e5a)))))) (q (q (q (q (q (w 0x29520ecc5f503de 0x1d9a26ac3c107a6 0x9222fac5d70b96 0x1bca3e7c247161a) (w 0x209a3f6c3bd079a 0x2212413c4330912 0x19f2419c4330286 0x218e1e4884f87a2)) (q (w 0x22e6109821f0c25 0x1392462c2f30fe9 0x13962a885590b16 0x95a51dc4830a45) (w 0xa0417880150032 0xf4c55f4281850e 0x17dc05a4aef8782 0x196205ac0030bbe))) (q (q (w 0x206c00d45f7838a 0xbec18e801495ff 0x2c16470867285f7 0x1d124b5c61512d5) (w 0x15b44ec4b09902a 0x218e10d886293b3 0x280a43cc16b10f1 0xd2416b4b0d8816)) (q (w 0xf041e98a48961f 0xfbc438817c9623 0x135c2ac859d108e 0x1c5412843ef8936) (w 0x1676178825a84a3 0x34238ac41115d5 0x21c606e86f90a8a 0x1e22575c73f0d89)))) (q (q (q (w 0x1041504b13927e 0xb62150c3970732 0x248c45c43998912 0x24fe49f82470492) (w 0x18b41238aa51171 0x1d424f82d89173 0x35c3af4b1584f6 0x1d7e01d85e481af)) (q (w 0x1dde25889930eed 0x1e2e25784b10f15 0x22ac30681a31371 0x1c723bbc7771326) (w 0x172c38ec8bb041e 0x9ca4dcc4d70b32 0x9ce16482c50046 0x1fda58bc49b1371))) (q (q (w 0x1e1c05a837586ea 0xdd400447f7852e 0xb24011805b0be2 0xc14b8787058a) (w 0x161a5800486eb 0x290c0b4833b0c31 0x18b456b82468677 0x290e19c88b88c33)) (q (w 0xacc13d89cf05a9 0x1cca4e7c83300ea 0x135c38e4b198906 0x4b44e7471d8b32) (w 0xf4c00a49cf904e 0xf0416a83190576 0x2c6e13d8075162a 0x1a2a58ccb190f21))))) (q (q (q (q (w 0x96a58ec67b0906 0x11ec3994b1f801e 0x11ec36d4b218efe 0xf245754b238dca) (w 0x2c1658286b8964b 0xdd2593c1fb0dc1 0x1edc59343758a3e 0x147e1e4873f164a)) (q (w 0x2c961a48355001d 0x9123f4c1d70fd1 0x15840d84b27836e 0x15415b41b18aae) (w 0x91a594c46308ca 0x25c05a4b2b8426 0x51c143844e965b 0x20264048a34965f))) (q (q (w 0x28d623f8265131d 0xe7a598c3b707b5 0x12542344b33881e 0xcf43c54b358556) (w 0xde41cf478b8f02 0x2ce611c86e6966f 0x236a4aec26512b9 0x153c1cf48db8a06)) (q (w 0x2cf625d82569677 0x8e259fc8b10dbd 0x7fc5824b41897e 0x1cc25a1c201160b) (w 0x1d943a187730d5e 0xc4418787d48d5f 0x118c02a81588fab 0x154c0ca4b4588ca)))) (q (q (q (w 0x17344794b478a92 0x99423a893c91e7 0x2bc10d88e89693 0x2d3610086c29697) (w 0x2240464b4f8ea6 0x4c4099856496a3 0x1b7411786de96a7 0x147c117863496ab)) (q (w 0x2d66152839e96af 0x14d25adc2651279 0x8bc3614b5d8642 0x2d662068b5896bf) (w 0x1b021f2c40d07c9 0x8bc3794b5f96be 0x157c23646f392de 0x25225b0c583073e))) (q (q (w 0x5415c49498b02 0x103432b4b638632 0x2cee2a48b3a8caf 0xf6a599c5811665) (w 0x1bda5b2c59f0b32 0x12f25b3c50d0562 0x237a25ec581081e 0x1f7a5b4c99d00aa)) (q (w 0x1f7e2a8855b0b16 0x2a0e43b891b1505 0x2dae2ab8563073d 0x2db612c825b073d) (w 0x13ac28085b70c75 0x2dc6100843096df 0x112a5b9c2630fe9 0x7ac09a853f1682))))))) (q (q (q (q (q (q (w 0x1cda5a0c21d03de 0x11a25bac22f0a3e 0x160c155812f0266 0x104c55f4b778d4a) (w 0x283459e4b79882a 0xaac2c1869305a2 0x1b7c28f8b54941b 0x2d562ec8a06967b)) (q (w 0x23025bdc3bf05e1 0x2dc2460c133025e 0x1acc009800d002e 0x276626b89d896fb) (w 0x4c00680170861 0xde42b78b5296ff 0x2e0441d86a29703 0x18bc2728b6f0a7a))) (q (q (w 0x4b435b880f13b2 0x1194234863302e6 0x1ad45ab863f0b06 0x4cc0098017001a) (w 0xf4433844e5825e 0x75407986a7101f 0x7ec0db8651148a 0x4bc096806f02ca)) (q (w 0x5c24183410ca6 0x342188013001a 0x2e043518013002e 0x139428085990d62) (w 0x18fc2c1846509d6 0x4cc09786b516ae 0x5c009800d0c66 0x2dbe1e78b7a89cb)))) (q (q (q (w 0x97c34a82990d51 0x21d443b86991076 0x2dbc00d822314ba 0x2dee009800d002e) (w 0x160c35184690562 0x1aa25c1c12f0266 0x28d429182c5031e 0x2e0c353812d067a)) (q (w 0x115435884690522 0x119427586a30fca 0x120c09781330b06 0x13ac3f284550d62) (w 0x4bc099858308ca 0x120c3f2886c831f 0x4c00686330902 0xa32436c4eb002e))) (q (q (w 0x15dc41283bb0502 0x75434c80b91126 0x103c44b80d303ea 0xde41c28013001a) (w 0xa364d886948173 0xcf452282c9036e 0x1a9a4d8c12f025a 0x3431989b10172)) (q (w 0x115435880170026 0x63c43687e50c76 0x119414882b109d6 0x4cc097858308d2) (w 0x5c009800d0c66 0x27a205cc6ab09ca 0x63e099812f0026 0x63c2bf88150d6d))))) (q (q (q (q (w 0x2e635580b90d4a 0x5c0c7c48b0861 0x1ef2272c013001a 0x22c435a486d915a) (w 0x4c006801716ae 0x1fc42bb81f09363 0x83c10e82230d32 0x3431a812d0262)) (q (w 0x91a098c013002e 0xe5c1cd89e98202 0xa445ab86b510ea 0x5c31d857f08da) (w 0x4cc355800d0026 0x2444551439b825e 0x122c248862f0d62 0x4c00680170d2a))) (q (q (w 0x28d6356869d08de 0x2a8e31e84910861 0x2d5c35a81310735 0xdc00680170026) (w 0x1a9405c89b108de 0x2e0e09887bc8737 0x1ad42b783d3132d 0x3431a83791706)) (q (w 0x2e024cbc013002e 0x207c3284b818b32 0xbc441280a50192 0x3400b854b0b3e) (w 0x26822a5c3790026 0x152c04f86a7081e 0x18ec5c086b50262 0x18d40bc8173132e)))) (q (q (q (w 0x152e0098017001a 0x994162833d1545 0x3400b84e50c5e 0x10c24cbc46f0026) (w 0x2dbc3384aa383f6 0x1ea45c1c8dd0d4e 0x60c46282f0970b 0x1e641de8b2b1216)) (q (w 0xf4400d810b14d6 0x3400b840707fe 0xac4356869d0026 0x114405683e8918b) (w 0x354407810b127e 0x1e8c53787b1007e 0x1ad44cb86a7118a 0x152c148869d170a))) (q (q (w 0x1aac2c188c10562 0x3431980b90736 0x2522056c0170026 0x2dbc35343e9881e) (w 0x203e46082b11302 0x1ad41f484210d4d 0x203c00d810b133e 0x203e009800d002e)) (q (w 0x5e40b985991341 0x259c51a41798b06 0xfdc48d8249084a 0x1ad45c1811307da) (w 0x18ec40783e702f2 0x2304158854b015a 0x34355839b0b06 0x2b605c80170026)))))) (q (q (q (q (q (w 0x103c59b8b7b0d45 0x122c35441798a1a 0xe6e29186950982 0x5e435886a7067a) (w 0x5c3f2863b0a02 0x13ac2378013001a 0x34c51c417988be 0x287c407c3a10a97)) (q (w 0x13ac05c84610d6e 0x1a9a462c013015a 0x24fe1f3840f14e2 0xef421582fd05e1) (w 0x18624a4c5cd0246 0x29c455387b50202 0x130c0dd86ad0d3a 0x148c355848b0c5e))) (q (q (w 0x1a5452281fb0ca2 0x34009846f067a 0x18bc1328973002e 0x252435386950916) (w 0x1a8c1a08653127e 0x14042868b810d62 0x18cc0bc86b5118a 0x13ac2378017001a)) (q (w 0x2b422f801308c2 0xe6a0bcc6ab0172 0x163c51a439b88de 0x130445b85250e9e) (w 0xcdc19784e50c5e 0x5c28086b10736 0x13ac2378013001a 0xcdc45886b6866f)))) (q (q (q (w 0x2d5c01b86b50262 0x11bc05681790d4a 0x3400b86330172 0x10c2056c6ab0026) (w 0x3400b80b9892a 0xdf434a41798026 0x252c291825f0656 0x1f9422a43378982)) (q (w 0x209c31783370c7a 0x2ddc01b86350262 0x4c006801702f2 0x29e43284179825a) (w 0x1d40b281fb036e 0x3400b83378d2a 0x11bc097812d0026 0x5e605686ab02f2))) (q (q (w 0x18fc2c18b350861 0x13ac0bc86b516ae 0x3400b8133025e 0x5e605686ab0026) (w 0x1a921cdc2ab1181 0xe6e355839b1362 0x18ec2bf80b908c9 0x1aac05681790736)) (q (w 0x3400b8133025e 0x222432840ad8026 0x3400b80a50192 0x13042d641798026) (w 0x1a5425186b10737 0x4c40bc820b0c5e 0x4b423780370c6a 0x3400b8b570d6a))))) (q (q (q (q (w 0x4b419b41798026 0x5c5ab86b5025e 0x5e60bc8013001a 0x82e099812d1501) (w 0x14cc195828d0591 0x914097812d036e 0xa5c25f84c10c7a 0x264c27580370262)) (q (w 0x4c5ab86b508f6 0x18c2146c00d002e 0x3441cb831701ae 0x16a4134853d0b1e) (w 0x264c131828d127a 0xa5c356869d085e 0x1ad423d80370262 0x3400b801316ae))) (q (q (w 0x1aa44df820a84d3 0xdc098863504d2 0x4c5ab86b508f6 0x1ad2105c00d002e) (w 0x5c0098b570b5a 0x126c2184269801a 0x16aa146c51b0c7a 0xdc09884590a76)) (q (w 0x4c5ab86b508f6 0xa3414b800d002e 0x12fc227825f058a 0x4b4354857304d2) (w 0x18d409882970266 0x2d5c35a847b006e 0x2b40bc86330416 0x4c006801716fa)))) (q (q (q (w 0x16342c787768267 0x1a743ea85ab08a6 0x98c01b8131052e 0x2d5c35a847b085e) (w 0x9a600680170026 0x4dc228874f0c25 0x1fdc41880a7087a 0x19440ec82c50046)) (q (w 0xb2401d84a903f6 0x10dc252851904d2 0xa5c10584530b0a 0x1a7401b81310d5a) (w 0x4cc4c988ab0346 0x2b40bc863308f6 0x3400b8b570d6a 0x16b2011cb7d0026))) (q (q (w 0xc4414a40a7887a 0x16ac2c787f50267 0x20c409b80a71236 0x1ab434e813104c6) (w 0x75423989b3085e 0x2bfc052897c82f3 0x5e435a83d70ade 0x18d415e843706f2)) (q (w 0x4c00b800d0c7e 0x2c9c0b24179815a 0x23c03a863d0946 0x4b441880a70d2a) (w 0x342398131025e 0x1a9a047c013002e 0xf5c00d83c913e6 0x1ad400680170026)))))))) (q (q (q (q (q (q (q (w 0x2b40bc86a1011e 0x4c00b800d0c6a 0x162c2c08b52811f 0x4c43de85ab0c76) (w 0x5c006863506f2 0x238400d412d8026 0x4b435a813187ae 0x4c00b800d0c6a)) (q (w 0x18d404786a90ae6 0x4c00680170c7e 0x4b65518698811f 0x4c0068017011e) (w 0x4c006812c811f 0x1054178412d802e 0x172c45d41798826 0xf6433841d98b32))) (q (q (w 0x207c10e821b0d6a 0x11440a8882c8417 0x9a6356869d15ae 0x474037807916a1) (w 0x5cc0db81c50ca6 0x3cc3388b7f05c6 0x8c096808f03aa 0x5c009800d16fa)) (q (w 0x2c413486b1048a 0x7544d9820b0156 0x2b4011812d011e 0x186c0e3417396fa) (w 0x179414ac10f051b 0x604416824702a2 0x2c413488310d3a 0x7544d9820b0156)))) (q (q (q (w 0x8c096808f015a 0x9140b9851916fa 0x82c05580b104d2 0x75404780ad1366) (w 0x5ce0968b7d0046 0x5e42c0819d05e1 0x9a64fa82028417 0x7d434a80d30e09)) (q (w 0x43c329881f014a 0x340ea82470212 0xcde09680170026 0x1f4222ac9f90741) (w 0x13b447783390486 0x212222fc6ad0d3a 0x18bc34484618a7a 0x1fd434a845f1522))) (q (q (w 0x86430a869d11da 0xf4435389b30422 0x87435a821b0ce2 0x1ab40ea80ad011e) (w 0x5c5be8023066e 0x117e0968013001a 0xe240bdc0ab02f5 0x5443dd836d094b)) (q (w 0x5e43da882d01a6 0x1a74185845f0c76 0x2b404789b30c22 0x844356821903aa) (w 0x8c31f8173066e 0x3400b812d16fa 0x13dc47e408f8026 0x34c10586b708be))))) (q (q (q (q (w 0x19c41e886a70f6a 0xcdc10e86b50436 0x18fc0b980ad025a 0x4c00680170046) (w 0x6a006c08f16fa 0xc6415c4013844e 0x98426387a0802f 0x116c14f84588047)) (q (w 0x2b605c8b76811f 0xbc205cc40f112d 0x1942096c3c70776 0xe8406987b51546) (w 0x192a0b9c00d04b2 0xe940bcc5830ffe 0x9640b983e71202 0x2db20b9c00d04b6))) (q (q (w 0x18ec2c0820b881e 0x29220b9c00d02e6 0xba417781730226 0x82a0b9c00d05ca) (w 0x1fd2105c581001a 0xce447883f712ee 0x20a41f383a901a6 0x96c12c824d0c3a)) (q (w 0x6ec0e08581001a 0x82c52481730492 0x3417782e505d2 0xe7c4fb82d2853f) (w 0x95c14f8b0100e6 0x194c2c0825b04b2 0x29240b984311376 0xbbc17282e90416)))) (q (q (q (w 0x256451c4173801a 0x18ea105c4ed0ffe 0xe9406981730f62 0xf9c006825b04b2) (w 0x5cc31d83e702f2 0x7d406983a082f3 0x3412c87ab0a7e 0x192c0b9863b02f2)) (q (w 0x340bc8b6d0b06 0x5e6313808e82e7 0x6543b6429f8c62 0xbc628c846f08fa) (w 0x11f417885750ed9 0xcde113839a85e3 0x18dc22dc4c11595 0x117e2b9856f0c5e))) (q (q (w 0x25bc5ab80c307c1 0xb9417482ef02e6 0xcdc31744a9801a 0x6c03a82d5093e) (w 0x12a41e483cb0c6e 0x96c12c82570726 0xba422f84311602 0xcde00682ef05ca)) (q (w 0xdc237807505a9 0x5cc4b7825904ae 0xb9417482ef1602 0xcdc31a8431001a) (w 0xcdc0fe8650866f 0xdc449863483fb 0x7f438b8b5705e2 0x25bc12d825704ba)))))) (q (q (q (q (q (w 0xb9417482ef02e6 0x10c419b8651001a 0x6360c6819083fb 0x9cc14b818f0c95) (w 0x296c2b981950c42 0x169c20f876d098e 0x187412e85190bce 0xdc31a8257049a)) (q (w 0x25bc5ab86370906 0xbbc17282e902e6 0xcf45b88717001a 0x4c2d5418f83fa) (w 0x292444986510796 0x18d412d8257031e 0x2d5c31b8483006e 0xb94174817312de))) (q (q (w 0x2dc438b800d05de 0x2a24227401383fa 0x12fc260876d0ae6 0x97400d82270b5a) (w 0x120c01b863504ae 0x5cc4b78b570c6e 0x3417782e505d2 0x14fc0fe8b710e2e)) (q (w 0xcf44e940138026 0xba40b9896f03fa 0x63e00682ef05ca 0x4c0c783cb1491) (w 0x7f424180370c6a 0x5cc4b78b710e2e 0x3417782e505d2 0x4c44986508027)))) (q (q (q (w 0xdc31a825b04ae 0x2dc438b81fd0906 0xb94174817312de 0x2082009c00d05de) (w 0x5c437b418f8812 0x12442ac859f0b42 0x5c62e98a030a02 0x64616889ed0329)) (q (w 0x4f20fec0c70725 0x75c0f481eb0162 0x1f5c1c341d78422 0xbc615888da84e7) (w 0xa0219bc1d51241 0x3141d283b1063e 0xe8218fc58306f2 0x3f2192c321064a))) (q (q (w 0xac445140f581ea 0x6d428a445f8b06 0x27642c48a728953 0x10240ce44c78ada) (w 0x13de15587b289cb 0x1e5a0fec27d03f9 0x87410d869107ae 0x162625087cc8a2b)) (q (w 0x2c03583990575 0x162e2e9893a8733 0xe9230ac9670849 0xbac1f0461981c2) (w 0xf9c519462185c6 0x2594152800e8c4f 0x194442181768ce3 0x295c2c18847166a))))) (q (q (q (q (w 0x1f8c2b684331412 0x5de237871b0d72 0x120c3f186390db5 0xbf455f469d8a32) (w 0x2afa18dc3b10636 0xd3c55f46a18776 0x2fc07646a386b6 0x6d60da80888d53)) (q (w 0x1aae07180e10ca1 0xa7a356c9070dc9 0x184214fc339126a 0xfe4211417982f2) (w 0x1ad645a8aec8d63 0x1ade1a68359157d 0xefc32b83cf157d 0x22b43cc41218242))) (q (q (w 0x2af23a7c6750e0b 0x12323bbc8b5079e 0x2792246ca070a9a 0x131626288cf0302) (w 0x153614882ab0d59 0x200a356c10f0491 0x2afa3d0c675115a 0x117c27b8a3704ea)) (q (w 0xf1c35047b386f2 0x1ecc20b869b0d43 0x1f361e38abe8f67 0x1ecc591845f0d41) (w 0xee42b247b386f2 0x26e04d809d0746 0xed418f80a10ac9 0x15cc1bc809b0726)))) (q (q (q (w 0xbc204dc4330b06 0x1364539409d8b06 0x27455f828105e3 0x295c41986510136) (w 0x120c21986b90dd6 0x11bc34c86db1646 0xc6c168409b8ae6 0x19d218fc6390556)) (q (w 0x196c55f83c3022e 0x1a6c195836306aa 0xc7c3f186b9162a 0x26e237809b04f6) (w 0x196a18fc07512f5 0xc7c1958363103a 0x105c35c863907ce 0x26e04d88bd0e36))) (q (q (w 0x1a7422f84090f99 0x1b843d986eb0fc6 0x1eea04dc3790136 0x286c15c431f96f2) (w 0xc9c0da43b98e32 0x2c8c1af87e2836b 0x1b6c24186ea8d37 0xd961b083650d3b)) (q (w 0x7143d9c1150491 0xd3c33a86eb0cb6 0x109c21483d10d6a 0xfe420f47cd967a) (w 0x10923eac32b0fa3 0x1fde19587d78226 0x1f363e688038dc2 0x19d4195810d0849))))))) (q (q (q (q (q (q (w 0x1b8417e8abf078a 0x196a3e6c7cd15da 0x1ae240ec363022e 0x2c8c45e84d7098e) (w 0x9c0208a58898f 0x1bba020c3970f3e 0x1f3437083978f52 0x14b429585bc8f3f)) (q (w 0x105c3f186b915e2 0xe8c38c86ab0556 0x34c18f452b8b02 0x22f446f814d03f2) (w 0xc6c29583671646 0xf6c17583b50766 0x1e7c37887cd05fa 0x26745b482b68a57))) (q (q (w 0xd9c59188bd056f 0x14ac39f86de8a5b 0x7143d0452b8dc2 0x2afc37583bf0f3f) (w 0x196c17e834706be 0x1f34377852b06ca 0x1e8643686f086cb 0x1bac35b8171077e)) (q (w 0xd9436d84830d72 0x1f34377831b0d32 0x2afa1b2c52b0d36 0x1a72295c347146e) (w 0xeec55f86b7068e 0x1bc234dc36505fa 0x2afc18c899d0f52 0x1b843e686ef05fa)))) (q (q (q (w 0x1b6c24186eb0d36 0x1bc2413c8bd1646 0x209c175852d151a 0x1a6c37082fd0656) (w 0x14b61b2809b0dbe 0x9ec2b984330329 0x2074413c46f0e36 0xf0c33a852d05fa)) (q (w 0x1a6c37087cd0656 0x20743f1483386ca 0xcac1e186751066 0x14b41b2869b0dc2) (w 0xd2441387e28d37 0xd94296869b157e 0x1b821b2c7cd05fa 0x2afc1a3852d93a6))) (q (q (w 0x18e436f82fd0656 0xeec296469b8636 0xcac31c86df0d36 0x2bc4371469b8636) (w 0xf6c1d9839e903b 0x1b7c2c1852b0556 0xc6c34d86dd006e 0x1a6e1b287cd05fa)) (q (w 0xbf455f83bf0e9d 0x2dca413c7cd0dde 0x163c2c881bd0386 0x13042f385290a76) (w 0x160c59f86f0837b 0x10cc24584630dee 0x1b9c36b81bd0dc6 0xc6418e830b0656))))) (q (q (q (q (w 0x209c35c834f0cb6 0x1f3437786eb06ca 0x274a0dec69b0db6 0x6f437081c38656) (w 0x1b7c2c18b368def 0x262c17583db0dee 0xbf418d81bd06ce 0x1e820dec69b0f9a)) (q (w 0x1adc1da83bf1406 0x1f34377831b084e 0x1f920dec803037a 0x1c64378869b8e1e) (w 0x130440e86b88def 0x1704378890f097e 0x1bac372839d0d56 0x132c10a84de873b))) (q (q (w 0x62c22386e30f92 0x154c3de8851097e 0xc7c0ce86f10a92 0x1b822a9c3ab0dae) (w 0xd8c1af865b107a 0x109c1ce481d8656 0xecc2a9881d1006 0x19c416682cf076a)) (q (w 0xcac34c82910632 0x1f3437782fd0636 0xb360de86e506ca 0xbf41a386f7157d) (w 0x1bbc0de82cd103a 0xd2c55f42cf8f9a 0x444378865b0e32 0xb3c37084250f52)))) (q (q (q (w 0x1bbc17e832b059a 0x4452942cd8f9a 0x10a43bb874e8023 0x1bbc3fb86e1084e) (w 0x4400b42cf8f9a 0x4438c87a08023 0xb3418d83bb077e 0x10a43e686ef037a)) (q (w 0x5e3d687a48023 0x5c378870f0681 0x1a8c5b1831d0cb6 0xc6c2138011157e) (w 0xb3c375836505fa 0x460de82cd0db6 0xde43d282790de1 0xd9c4c582eb07b6))) (q (q (w 0xb3c37582fd0022 0x1bbc0de86e5059a 0x1e7c32d40118f9a 0x1b841e583bb0d46) (w 0x1b743e686ef0fee 0xd9400886df006e 0x14b41dd86b6837b 0x1b7419581bd0dd6)) (q (w 0xd9400886df006e 0x5a0dec7e70023 0x21a2166c31d0632 0x16dc0fa84df0a8a) (w 0x10bc47c42cf8b1a 0xd9627686088637 0x1baa1b3c0f70e09 0x6f416b84a30ffe)))))) (q (q (q (q (q (w 0x19d21cec6e500ea 0x1bbc1eb83b387be 0x134c27d8a9a8a5b 0xf2437044fb924a) (w 0x9ac20f86dd0aa7 0x1b8217ac6ef05ea 0x1b7413783c9067a 0x153455b426f8dde)) (q (w 0x14a4195826f10ce 0x1fd430f81810d72 0x97c01482f50bd2 0x13cc3878a67087e) (w 0x1b5c28c880909ea 0x14ec2dd89410dce 0x1bbc59e85b90b26 0xdf2137c4370f3a))) (q (q (w 0xcac35c837d8946 0x44c21145298dd6 0x61c56745298a52 0x1b8427b86e509be) (w 0x250436b88670a52 0x16ec2dc85930a76 0x10dc3ce86ef167a 0x137e12f826f0dd6)) (q (w 0x1bbc1e4852d0dc1 0x128c35c44f78f3a 0x12fc1af852f0a5b 0x14a422086e114c6) (w 0x13dc36e886709be 0x13ac2dc853b04be 0x10dc3ce86ef0b76 0x13ea220c26f0dd6)))) (q (q (q (w 0x110421f84430312 0x16ec4a086e70dae 0x1e742dc85930a76 0x107c2a9426f84de) (w 0xbd436e843f05ee 0x1bbc3d1826f0d12 0x9be3ce85b90a76 0x1bc217ac9331369)) (q (w 0x280a220c5cb0d62 0x1aac14144df96f2 0x140452584de89ef 0x5dc23785990b96) (w 0x137e44886ed167a 0xd8c32d81110d61 0x1d416b86e10656 0x1ae40bb846f0e02))) (q (q (w 0x137c3788b3d0556 0x105e44886ed082e 0x135c23781bd0a71 0x1bb459e8177082e) (w 0x46c22044df9122 0x1b8419583630cb6 0x2cf420b81770fc2 0x110626f88910dda)) (q (w 0x1bc43f088fd0dc1 0x14cc27584df0b96 0x5dc20b84d70882 0x11bc44886ed167a) (w 0x110608d8248882f 0x1c0226fc3bd0dc1 0x137c1e686990ce2 0x2cf40bb86b90dc2))))) (q (q (q (q (w 0x196c22088910dda 0x105c0db86b903a2 0x22443768b3d02ee 0x105e1d38aec82ef) (w 0x110437044df967a 0x744355865b09be 0x6dc26b8b3d15e2 0x44c37044418d72)) (q (w 0x13ee22087e109bf 0x11043f086e10842 0x93e013824e8a53 0x26e437883f90a51) (w 0x11043f086e109f6 0x250c38744418932 0x93c1c444fb89d6 0x127c35c4529870e))) (q (q (w 0xa7c2a085288c13 0x2824009429f8672 0x159402880a10362 0x210455f837f143a) (w 0x10cc24484690a1a 0x1bac2b682ab1286 0x166459e85810882 0xfa444086e08143)) (q (w 0x2cf427584fb0de2 0xe820d8c4410dd6 0x44c0d845298ce2 0x13ec37883e90dc2) (w 0x6c62208b3d09d6 0x2cf41bc890515dd 0x1094198829e8c3f 0xeac1e286750232)))) (q (q (q (w 0x2cf41ca86e70dae 0x1b740d88437057a 0x1b9422086eb0c3e 0xa7a358c1770142) (w 0x464212833111e2 0x1ac455f83d90cea 0xaf41ca86e70dae 0x187c36e81b1086e)) (q (w 0x28437284410dd6 0xa7e59e890502ee 0x19c41a5860914fd 0x26ec32d8699157e) (w 0xa7c1bf84410dd6 0x1f6c35c4609967a 0x157c30484e104ee 0x2b9214fc56d053e))) (q (q (w 0xf94304c1090e26 0xfa425e85cd0a26 0x1bac59e829f0dc2 0xb4a050c0a10882) (w 0xd94372429f80be 0xf9c40782910556 0x6c405086f10b76 0x5dc59e84410dd6)) (q (w 0xf9c4078b3c8143 0x2843718b3d0a9a 0x125435c41b18b76 0x29bc220c14d08ce) (w 0x6c438782ab09d6 0xe82289c519167a 0x2cf40d8870f0556 0x144e28983e70a32)))))))))) (q (q (q (w 0x144c069844103f1 0x6c438782ab09d6 0x4820d8cb3d0a32 0x1b8433a865b0b9a) (w 0x2cf4089810b021e 0x5944a682d48243 0x9240db86b9092a 0x1ac0fc814d0242)) (q (w 0xaac34986ab01c6 0x34c0d886f1167a 0x76c0ee8a408883 0x6ec0fc81f502a2) (w 0x7409082490382 0x2cf437386d70d56 0x1b9406981b10de2 0x103c47941c18882))) (q (q (w 0x90603582408883 0xaac37288810f91 0x1b8c0bb83a10522 0x144e0e08b3d0142) (w 0x144e28983e70841 0x2cf428984170dc1 0x6c437881210382 0x6c62c0892a8243)) (q (w 0x9ba0e0caed0dc1 0xf9c05086e302ee 0x292c27587c8882f 0x28437181770946) (w 0x2cf415586e50522 0x172c35c81210dd6 0x2de409086eb0de2 0x105e59e84170de2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,8560329695528098078856),(3,609136020754357694537387278470),(4,1769950938648330244),(6,163),(7,119860593524869),(8,114911045689396),(9,80273342496881),(10,119860593524871),(11,77380661366792630587482310),(12,119860593524883),(13,702641815212294172),(17,563012081533165641),(23,7674566192526900969608),(27,6980034645),(32,232759024658543935502294417429),(35,9187519004480523280552),(36,122060220211335),(38,13825794191),(51,923348437818286213),(62,7933032307332180639879),(64,1031448024156020871),(69,87970863448114),(71,807170154911494033511581073480),(73,1368114),(77,7933059317379904643124),(78,8892375605650516533455),(79,794684),(80,1139536613296472116),(81,118209647952019),(83,563005483389517861),(84,139650057355351),(86,69822882408029478682918998),(90,3099179116718851145732),(92,9408947486809692741782),(98,8523395679379461947524),(103,959382182841196677),(104,463918595878494230),(107,1787976885251268612),(109,77380144848953015792959657),(119,1548385),(121,46732801359901),(122,539798683504857145109359263884),(124,5704687645),(125,3837377677628094857224),(130,8449545644995674964101),(139,53331682893841),(144,1139521218723848244),(147,247607957346947703477347958790),(148,15089819494550180372486),(149,218259904036963),(150,123709354000547),(152,9335011848291005530165),(153,3837386691974577856580),(157,1315079681447600132),(158,1315106069726666756),(164,810742502202318980),(165,1026919682631049348),(169,32040297616812779986280454),(172,95668787273862),(173,126455515504774),(180,1769972931565568044),(183,138551150149788),(184,77077913371531361771659426),(185,968354193227153521),(186,2080959),(187,1139521218723782708),(188,149741855825782718108923087000120150310956),(189,14647097636781151133702),(190,102266259734690),(195,468429893160902701),(198,9003042556542897758381),(199,9076811514592211124359),(200,5111771407403501709985382783303876),(201,123705863577628),(202,623995533130310267332200071364),(206,1108007568822427798),(208,3355828239),(212,5172640919437395312998133433540770),(214,9408924972111030116527),(216,9408979020804720935127),(218,16040190086),(220,385041),(222,14027227188),(224,1139523967502778420),(225,14026547287),(228,837766848812695697),(235,10773348945742319231020),(236,1148557009375502524),(240,8892375602350102446216),(254,1098995421161267333),(260,1040449725517054102),(261,968382780059557991),(274,68723033915437),(278,1139514621721690274),(279,16979255381),(280,851279847053607069),(281,32039670540121858879045636),(283,1139514621251829917),(284,68727664902197),(285,563017031214735413),(287,1080989266169765993),(288,950370033166598281),(294,80273342496835),(295,262473514794756239832910438421),(296,1080990367828877417),(298,77078356174462170833584300),(299,887298196832829572),(300,896305396087570564),(301,950348591616016516),(302,124804368744580),(305,4612154448320548937801),(308,9150490383051824218260),(311,6641399880869498044468),(312,30225949719762040749342724),(313,3837377677628094840868),(316,69827377897575),(320,1031444175731146949),(321,1040449725517078678),(324,1026937276964864197),(325,954875284611965060),(326,14610325736477352624144),(327,70126110207823587592184006),(329,69825498636373),(330,14610325736477352624161),(332,1040457421158785193),(334,11275567164),(335,936859236700815495),(336,2150187986168168849249794175631432),(337,12027736550504854511622),(345,125908377215123),(347,77077913371533560258347208),(348,1035941177416278150),(349,1035945575865442438),(352,1035953272043544681),(353,8892407127547896733865),(358,9445881505704490705103),(359,2576175535806744140762250765238294),(365,9335137996365948010692),(367,1031441426750709908),(368,15053020595190753755202),(370,923326993851793540),(371,138553499222172),(372,932334193106534532),(374,77078319244940828349309135),(375,986377388634980484),(376,9003096602489420095684),(378,468430992672440327),(381,1076480171736342663),(392,468430992672694351),(397,4612231016111619743812),(399,77076954046252389009375284),(402,131406069620886),(411,8389042212),(412,62128917159968),(413,1248986026960004440160805377741181053844176940),(416,508967238012313617),(418,2271892346101135253292025345753104),(430,72845344589573134576918664),(434,572019282063188038),(435,12080619549),(442,279808000407376934013661224976),(443,2150158273189152981948456065581074),(446,1085481872896065705),(459,1135006070667485236),(460,567041223198826935265332330629),(461,68727060865084),(462,569513173899431955608791400500),(464,122060220711062),(467,1013428127551529110),(473,810733701343985716),(476,631423777459952433327421112520),(494,9371981942711529709673),(495,6510329885),(498,9445746393866841956512),(500,1148557009174143191),(503,633901773933556344464017268898),(510,468430992873914404),(512,572025877991931983),(513,8892235975917911220360),(523,9335056914528211468340),(536,92368775725188),(538,15436906723),(540,4501496501875354517541),(544,77078356133924276428005582),(549,1062977070777794724),(552,1823994134176776196),(554,122060220710965),(557,68727060865077),(559,1040455223410835663),(560,8523620435),(563,1071984270166769830),(565,1108003719121903763),(579,140754200355045),(582,1153061709051470055),(594,14647097645578116833286),(596,1144046262788145295),(603,1135037413527748780),(604,508963938873499696),(605,1044949476249747589),(606,1148557008301646014),(610,4686017992406457950253),(611,5132046380903403782527465351356468),(615,13429788193594314358860),(616,13429734148748914294828),(617,13429788193594314162220),(618,139102516789416),(622,8486204891529061244949),(623,123157382332449),(625,626467786025566774630070681732),(626,1108009218089869462),(627,1135039063399170220),(628,1144045712428294318),(635,69823399128562964693549108),(637,594280437793160743656610455604),(638,13503521126143398363185),(639,13503584177088541343790),(642,74357830281905344559308966),(647,8486529217774857560160),(650,1144031411796680757),(651,1144045712428351662),(655,16980287575),(656,37480722203630075017445425),(660,67103426737414140121596054),(661,571996308160240326075376631860),(662,1085495616791281716),(677,10134478958),(681,1139527815793475636),(700,9187577554574884798590),(708,1139547611097391305),(709,77077913376038260135559344),(717,76473634987712128990462130),(718,65894242622850078675615876),(721,74357940935341590908985522),(736,633902378359595187678180262094),(737,1153061708313116862),(738,105014636109975),(751,1751936540138848260),(752,69827377897573),(753,1751958533056086060),(754,1787965337157812228),(755,68727664943205),(756,14352044320389790793794),(757,1842008532686258180),(758,486445941139333188),(761,9408979023553701355727),(762,1157564208629399648),(763,92368641335345),(764,3252501),(765,981897982155915292),(766,3318043),(768,3219749),(769,32038674276312695781498884),(770,19949194683203772953444356),(771,3350821),(772,1013408883010314292),(773,30830043577577798159613956),(774,14499618272979467206722),(775,572025879535558743),(776,1783483730447679532),(777,1819512527466643500),(778,563003285440143392),(779,2271773491464582780496249394085892),(780,1108003719927611539),(782,80273342496875),(784,138553499181212),(785,277331515718200808123054522372),(787,532376483951850966704941203551),(788,3318087),(790,14942340130748496445506),(791,1026900988382969956),(792,14610298737421724516418),(793,900800198816596040),(794,954843394345042004),(795,1134987379439861884),(796,1040453574143418569),(797,1143994578694602878),(798,1080944183911415920),(799,963850593599782998),(801,9408924972109151125557),(805,1035908187637710950),(807,1008886589873487968),(808,810728206269186100),(809,657604719426961424),(811,9445746393866841620625),(814,1108003719927685270),(815,3837377668281373466660),(824,8043748802220925706402),(827,20605326119329653072614739004164243522),(828,1085494518890438791),(836,55531042127949),(841,127008023060627),(843,116561655931045),(845,8855473082259450339380),(846,8855337974270226407476),(847,138548934582325),(848,1013427027972620340),(849,8302016732799110881332),(852,720662262109503621),(853,968372886065676340),(854,393233),(855,623994622598536329341751165000),(858,633901773564549397697394901044),(859,8892344073304956895284),(862,1117012568181407864),(870,124809201172684),(876,1085493419378811013),(884,554003234286264358),(889,9335034403677772824780),(890,86321663098964),(892,712754),(894,9408852910117267865652),(896,1085491218744918185),(897,2150145887743282344719585862893574),(898,98966516506653),(899,1062977070777794597),(900,9445881522749001416890),(901,1116979029250982008),(902,77380144857966262831538351),(903,8855473082259450224692),(904,1013429776953188487),(906,1148557008704381135),(907,1116972980930379896),(908,140202431144134),(909,8855464075059792781364),(910,633902378470253129724186075168),(911,9372026978707803414633),(915,1080990369707925609),(927,794711),(935,98966516506676),(943,14647012053542475210756),(950,1026940575633997924),(961,9371972920119112179817),(963,57181517570055),(965,1080922741421121609),(972,491549),(973,463922444504809545),(974,8523849822),(977,8523595859),(978,1148536116574019782),(979,468430990793293846),(980,8523849825),(981,69827176570983),(982,1153061708313116883),(983,1007638),(984,8523595798),(985,3221463057),(986,434198),(987,712757),(988,5839167508),(989,1148539965200285846),(990,8523849788),(991,5839142982),(992,5839167558),(993,8523538517),(994,9002970490153102114949),(995,8744567407048492089396),(996,495453140528439366),(997,2271904730338006202848682145497134),(999,1819516378978623520),(1000,8523620432),(1001,999917328266281095),(1002,14026793057),(1003,794704),(1004,69827377405981),(1005,73753182891143743537709225),(1006,74357498236005668642955430),(1007,138003138920575),(1009,8855473082259047522356),(1010,8523849838),(1011,983092),(1012,3689646084756466712582),(1013,999917328266346631),(1014,1139534415011627092),(1015,10469965852),(1016,81919253839900),(1017,3557064724),(1018,262470492037476332793191841836),(1020,1108003719121911891),(1021,7933005284632488460420),(1022,1026930674324349033),(1023,69826572509278),(1024,1044947826982305928),(1026,1013396237888684168),(1027,17047691390),(1029,46733808001044),(1030,16711942240),(1032,9445746390018014355616),(1033,8560329690577946796126),(1034,1040471),(1035,1040445326731427912),(1036,29140413816852),(1037,3557007380),(1039,4026966036),(1040,1108007568553951367),(1041,8523849781),(1042,1098995421161300116),(1044,508960090515644448),(1045,794672),(1046,434214),(1047,9445881522749001547998),(1048,4026966052),(1050,309519165997544756919495245870),(1051,37783101313563761207377956),(1052,572010484829143110),(1053,55531042127945),(1054,6510215185),(1055,13221142610),(1058,57181517258799),(1061,486445941139349572),(1062,9003074085041039228997),(1063,1139534415010627612),(1064,8523849836),(1065,46734747541533),(1066,55531042054164),(1067,8389042196),(1068,62128917127200),(1069,9445818464106941382829),(1070,8389042208),(1071,633901471333153050184327495884),(1072,1148555905367113890),(1073,1139534406420504629),(1074,74357940935341591244529842),(1075,8412616116498780954676),(1076,563017029335531597),(1077,9999917124),(1078,98966516523133),(1079,6510157841),(1080,6912925769),(1081,4612194984565888819268),(1082,8389287996),(1083,68725181546556),(1084,1564845),(1085,382843355278901268),(1086,936835043887792261),(1087,8523595827),(1089,47834460635158),(1090,8560320698775009263749),(1091,47833453846550),(1092,68723503702036),(1093,562979093835128852),(1094,1144031964371361887),(1095,4868332964281059952613237246247048),(1096,2039860),(1097,117112082825397),(1098,8892267485169968095374),(1100,1368117),(1101,1450016),(1102,9003056068993060470893),(1103,1318972),(1104,9445818464106941358256),(1106,1108009218089869510),(1107,454892702778163205),(1108,468430992873742368),(1110,98966516506685),(1111,9408924972109151125670),(1112,8523849815),(1113,4026769425),(1114,9445818456958974943392),(1116,279806488733480985624857280541),(1117,9445872513900143747260),(1119,41211057936378048911392574108870181030),(1121,118211795779765),(1123,1148541614467629206),(1124,8892371100950437871782),(1125,8781690636508180562086),(1126,1148541614467727510),(1128,8523849757),(1129,4464621031974131597329),(1130,544992186539229222),(1131,9298185943824139755625),(1132,8892371098750475092104),(1134,1024029),(1135,1148550411634647206),(1136,434205),(1137,16040059002),(1138,563009334029361188),(1139,4169432588350818648072),(1140,382843355748802580),(1141,9445881522749001294014),(1142,8523620443),(1143,123314603042287727034376258),(1144,6510305312),(1146,180243),(1147,69825498669088),(1149,131957302001836),(1151,7674777890300112208007),(1153,53332622778385),(1154,1148536116574019785),(1155,572019281996062790),(1156,62870636594536924620849285),(1157,8523227183),(1158,1144034165945630846),(1160,563007134804353069),(1161,572025879736918069),(1162,563012082808430628),(1163,1024107),(1164,68726054076475),(1165,1024059),(1166,8892362091551220351172),(1167,69827176046639),(1169,69825296998447),(1170,307042983687519092713074475052),(1171,68727060406304),(1172,37480832969660160073408558),(1174,1085491218744680517),(1175,8389402677),(1176,563007134804648013),(1177,468430992672219143),(1178,3837386691975785865248),(1179,4058752127208774099017),(1180,1639378441399312433),(1182,486445941273698372),(1184,8523595835),(1186,9408924972110828986569),(1187,1548320),(1189,4612172464368527114300),(1190,108312969494662),(1191,8389091360),(1192,1148550411231879313),(1193,77077913371529712034717864),(1194,14966317181),(1195,118207567093831),(1197,468429892288651341),(1198,481942341511979081),(1199,8523726907),(1200,623995532539951397781544075412),(1201,55528894382125),(1203,68725181653069),(1204,2271899778577775274351287710793772),(1205,277332120402588641210264829996),(1206,12064648055249806393410),(1207,981902380337037398),(1208,2576128491365168170659189658861612),(1209,6107603012),(1210,1139547058992291960),(1212,8560329699926614810760),(1214,73752887671172173986431108),(1215,8523620384),(1216,794718),(1217,604183655986723406334272274580),(1218,122408425186410819356295234),(1219,609139345669368572183893950536),(1220,9408979020804116619421),(1222,70126220933327874010955926),(1223,4612194982366664106052),(1224,8560226111637156855941),(1225,495452590638293065),(1226,70126110207819738898301060),(1228,594281344819665938696702656648),(1229,495453140528414767),(1230,1148550411634647238),(1231,8388870173),(1233,3837359659931050475552),(1234,1842000837849948164),(1235,3154378774),(1236,1031442526463664276),(1237,2271899776763833106577235863183421),(1238,68726255427661),(1239,8389353532),(1241,6912622639),(1243,896324634722041929),(1245,7584096273),(1246,53331683303456),(1247,15905824828),(1248,4021858626415561875526),(1249,88255422209552704338296836),(1250,572025879736934494),(1251,69826572509281),(1252,153825244167971891649420989353918298628128),(1253,14965989461),(1254,1035937876733272169),(1255,8560329707623531749545),(1256,1080990365681393769),(1257,6510272592),(1258,1080973873006977129),(1259,92369514045574),(1260,1139543212379906212),(1261,1108003720128938134),(1262,307042983687519092713074475045),(1263,168798665395766635555250806367116616826946),(1264,3837377684775725768740),(1265,77380144848956865694474416),(1266,508966138433806372),(1267,8388976672),(1268,6375833623),(1269,122060220784775),(1271,810715010317434962),(1272,6510051357),(1273,6509994013),(1276,1237045),(1277,1108007568553951285),(1278,9076883578784056991945),(1279,9408884439714182586569),(1280,9187518998432538239112),(1281,9445881521099398504670),(1282,1076417492459208774),(1285,9187577559523157352663),(1286,574474001627545014367587459234),(1287,69827377766487),(1288,8560329692229227577479),(1289,87970997764105),(1290,1153054010859307153),(1291,936859236700815493),(1292,8781695141207319584934),(1293,1108007568822427783),(1294,1148538315932745878),(1295,14966317166),(1296,1237042),(1297,1918587496001439842308),(1298,53331213131793),(1299,139652338819167),(1300,1080989268317249641),(1301,85771571437601),(1302,901257829432703996034072281156),(1303,123705862881296),(1304,508963937866604583),(1307,1040455223679312073),(1308,8523726870),(1309,4464621033075992297545),(1310,4464566973385440542788),(1311,139653010940110),(1313,279806488991789446951831076893),(1314,4169459613798484222000),(1315,69826371133527),(1316,1008926177124515936),(1317,77380587593335931865243849),(1318,1139520663330553884),(1319,923348437818704008),(1320,73752334255336415106220165),(1322,119860593524904),(1326,68725181423645),(1327,262470492295739760873408970758),(1328,9999654948),(1330,9076870068535266394247),(1331,279807395833728110513388732462),(1332,9999712309),(1333,393245),(1334,60150036978055297937506438),(1335,8523595814),(1337,9003096605238333579460),(1338,382843355815911461),(1339,4501275802401721557015),(1340,8389042224),(1341,1842030525804879918),(1342,572013783833829449),(1343,1044949476249747601),(1345,2535563670948754542755929020448814),(1346,8389492827),(1347,1652879341253935148),(1349,69827377856572),(1350,69825498636368),(1351,309522188201359284755134529580),(1353,1035941177416278159),(1354,454910297112125460),(1355,55531444805705),(1356,2150098843603384418180325745795078),(1358,53331481927712),(1359,7583793197),(1360,8389533741),(1362,7583686688),(1363,468426593351049284),(1364,563017029469773901),(1365,712723),(1366,76471790025011701868167220),(1367,1035953269896061033),(1368,3209967671400791711748),(1369,9408924972660920434886),(1370,1135026966690889852),(1372,47834259169287),(1373,1067443828376248418),(1375,981897982156111924),(1376,9003096601389706879145),(1377,1085493417432424617),(1378,5192886172401683367290121199845428),(1379,9445881522747390468275),(1380,604169449632427742867517317268),(1381,8389492789),(1382,68723503702052),(1384,92369446740029),(1385,16912916604),(1386,30225580730828577084424198),(1387,1819512527668027438),(1388,4612176966316739493941),(1389,69827176570927),(1390,628947897750361596845895303334),(1391,1117016416471720056),(1392,9445881507353221210272),(1393,508963939410526255),(1395,123708883837075),(1396,5839167556),(1397,15033761879),(1398,1139534414608760884),(1399,1139527817538994228),(1401,3136216737647807332357),(1402,653663775765798617456075390980),(1403,34156176262752335741722694),(1404,1139547611298930919),(1405,8855464099249048592480),(1406,139644487000149),(1408,981897982156275784),(1409,1026930677478531177),(1410,16711483548),(1411,1035920279111114825),(1412,139652204519508),(1413,1013429776953188485),(1414,77380661420846272550281435),(1415,8892375592454497812616),(1416,1139533865322922080),(1417,17046528094),(1418,1031441426616492201),(1419,77078356138427322540498976),(1420,9372026963314640625769),(1421,626467786062473783474191409321),(1422,8855337961076086874140),(1423,65894242622850079749456006),(1424,9371981927318366920809),(1425,8486403092796035375156),(1426,1085487370991116421),(1427,1450044),(1428,609138438975003871660595593416),(1430,3099179117818564100100),(1431,73753182891143744342892677),(1432,1135030265628426395),(1433,1148541614467727558),(1435,1108007568553976006),(1436,810716660591591531),(1437,134705074331846),(1438,139102583685172),(1439,963869284827635764),(1440,8560320682276428357652),(1441,2039964),(1442,74357719601440902301991080),(1443,76171440408285519812329668),(1444,486445391383535689),(1445,46733808017437),(1446,16711860310),(1447,14362280022),(1450,1121530463808970977),(1452,9076811512392852299977),(1453,3984965150914137202761),(1454,77380144848943670346965168),(1455,139102583947432),(1456,8781690632659889864870),(1458,1148555908722884812),(1459,9408884439714182652111),(1461,122060220711091),(1462,74357129229031411410845828),(1463,123708883886237),(1466,139103254085719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506472,get4 s2506472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c4289c97f0de1 0x1bac0bb87c909d6 0xaac37282910242 0x70408880a10dc6) (w 0x196c59e82a5082e 0x14cc55d81648223 0x1ae425181d100e6 0x1f2422e84eb029a)) (q (w 0x1b94217829102ee 0x2843718b3d0556 0x484375811106c6 0x4461e686e080e7) (w 0x4441e4852d051d 0x1bac1af80730142 0xb4a088c6e10242 0x2afc1c083010482))) (q (q (w 0x1cc34c8719073e 0x1bb40088b3d0b02 0x2afa008c6f11122 0x4420e0c3d9078a) (w 0x441f381130842 0xfe413740118222 0x44405086e302ee 0x9be1ce86b88223)) (q (w 0x12ea008c1110021 0x1cc1d086ab0a5a 0x48437580110692 0x1cc1374111967a) (w 0x44420a86f107ce 0x261a088cb3d0022 0x4442c1848f141a 0xaf459e83950d32)))) (q (q (q (w 0x48437580110692 0xe764ef893c8223 0x105e28384150361 0xb4c12f89730739) (w 0x1b9421786890482 0xe041bc89fd0dba 0x4442aa836d0abe 0x1cc008830b0692)) (q (w 0x28437181210dd6 0x2cf434c86d702ee 0x1a244ee40118b4a 0xe1a039c9e116b6) (w 0x121404e40a184c2 0xb1418a85ba813b 0x1b5c49283f5065a 0x169400886db0a32))) (q (q (w 0x9401e86048223 0xdcc1c682cb058a 0x624088868912b6 0x25cc36b89e1087e) (w 0x1bb400886db0902 0x150441d41119122 0x1b6c37188670222 0x25cc4ee41118022)) (q (w 0xc3c19a884b04e6 0x19d408c8421084a 0x2bbc36e88670382 0x120436b8aed0dc2) (w 0x1bb437180110db6 0x48628c85a51122 0xb14165803d0545 0x706196841e82ef))))) (q (q (q (q (w 0x194484431587ea 0xe760de842a80cb 0x2661d6809906ed 0x1bc2104c2b50411) (w 0xe842c083e704de 0xab427b80e3074a 0x9be36d83790016 0xdde37783cb0e9d)) (q (w 0x1a435c43ad8792 0xf541d9445d8d56 0x1bc43dd831f07ce 0x144a27bc3790f52) (w 0xf4c33a831f021a 0xde427b86ef07ae 0x1b8222ec45d09ef 0x2521d6c45d075a))) (q (q (w 0x6dc03b811d037a 0x44c04f8249115a 0x11741e586e088bb 0xebc078445d8e9e) (w 0x114403f81070206 0x91c11086130bfa 0x117432d810f0372 0x76c0ee874f01ee)) (q (w 0x7437386d703ea 0x1fe1d680d30d56 0x108420b83f90de1 0x434212833d0dd6) (w 0xf2433a86e115de 0x1fe03f86ef07ae 0x2b8c2c881870c05 0x130447285e70b5a)))) (q (q (q (w 0x10bc35c837d0dd6 0x1b8c16982ab0dca 0x26a413e86ef037a 0x26c03f86db0022) (w 0x1aac00e80c70fce 0x179a03fc3ad0dce 0x3c60538187151e 0x5cc086882904dd)) (q (w 0xe1406387f10176 0x1eec1f388cd0dc2 0x2792081c07f06f2 0x1bbc260893d01e2) (w 0x13bc08188250ade 0xbcc04d86e70dae 0x10bc03f8379063e 0x62c48d816881e3))) (q (q (w 0x18342c785ab0b4e 0x1b9c36b84ff0c92 0xbcc0768109126a 0x41e1ef87f08207) (w 0x1bac09086ef0206 0x1f2446a81a301e2 0xc7c04d83ad085e 0x1b8432e83850b66)) (q (w 0xa443dd83e7119a 0xde403f8581074a 0x29b41d9409b886e 0xad436d89030cb6) (w 0x1a6404d86e50556 0x1b842c083a5075a 0xde43dd83e7119a 0x41c1c9409b80fe)))))) (q (q (q (q (q (w 0x26c37185730502 0x1b842c0865d070a 0x1eec20983e7119a 0x13da04dc07f06f2) (w 0x1e74377855300fe 0x2012078c09b0de2 0xf2437741038186 0xfe437081030e9e)) (q (w 0x1bc403f83ad01e2 0x1ea4370407f8136 0x3c62c183a28137 0x40e1b289570ffd) (w 0x260203fc07f0fcd 0x103455f410787f2 0x60c124410d8812 0x61e2cf85c08307))) (q (q (w 0xa2a137c32d1379 0x2a52140c0310606 0xc0e13284c10bda 0x1e7218fc2010da5) (w 0xe0c2d143ad87f6 0xebe111867c8707 0x166a1d9c0130c79 0x147c36143df86fe)) (q (w 0x2f406583b287f7 0x32e0878664817b 0x1b0222ec9d50da1 0x212a277c6c3006e) (w 0x31c17444f784ca 0xf1c52a40bb8176 0x123c16a40c78776 0x144e12c82570766)))) (q (q (q (w 0x9d4296c35505b1 0x29cc34b89d88a9b 0x160405c455389ae 0x15561c086508173) (w 0x2a1a2cdc40d15d9 0x16a227ec4fd1216 0x6161108245030a 0xbde42882f71381)) (q (w 0x1fb22d1c56715f1 0xf2458845a98792 0x12362e7848c8bcf 0x2cba2e7c49f139d) (w 0xdfc0c745ed8aea 0x17f61c08618831f 0xfba166c4150599 0x120407d43ef801a))) (q (q (w 0x14ae1a9852a81f7 0x25aa00bc415002d 0x12640d446038962 0x173e2e78b1a8353) (w 0x9ca097c12f1419 0xf9c5b6427384ca 0x186608c8a428c0b 0x187e398847b0ef9)) (q (w 0x18f63be84730ee5 0x1df2344c35f0b15 0x2b6c309469788ee 0x12cc4f746b18c5a) (w 0x20fc0c844b3896a 0xdbc11788830522 0x9c20c8c03708de 0x3740c8427185f2))))) (q (q (q (q (w 0x8fc35c84330aea 0x1c1a0c8c03713a2 0x97c5658acd097e 0x6441c386f7843a) (w 0x11bc1b7823f0da6 0x1e3a0c8c22f006e 0x2bc40f46978d2e 0x1efa383c68f0d3e)) (q (w 0xe1c12f82d50522 0x1d401b846f06de 0xa443e041918322 0x1c060c887010e27) (w 0x93a3bbc22f0da6 0x93e1c38389122e 0xbc2257c4af1671 0x2c4c150479f84ee))) (q (q (w 0x114c15e82a1880a 0x10042c68aa90b66 0xeb63bb83ad06de 0x26bc54289ab12e5) (w 0x267216ec36f05ba 0x6400a800f04b2 0x27fc36a47a1921a 0x64401b846f0f42)) (q (w 0xeb400687010866 0x11940d38b448f7f 0x214c34845338a66 0xf3c29985010de2) (w 0x13643cf85490aea 0xdc237836f0f7e 0x1c04219819106be 0x167c58644d9875a)))) (q (q (q (w 0x136436a85338ba6 0xeb60c88701075a 0xbe42d682231561 0x220c15d830b049e) (w 0x784148805f0dee 0xe1c12f8027123a 0xdbc1ca82dd0712 0x64428c82bd08de)) (q (w 0xdc3bb83ad086e 0xb7421d89728447 0x2aba16ec037150a 0xeb601b82230e02) (w 0x16342008aa90541 0x146415e836f05ba 0x16cc1d684530322 0x217c182852e8543))) (q (q (w 0xa8436a85010ba6 0x11bc11787010da6 0x88c0c8835f006e 0x69c2324191875a) (w 0x69e2bf855910c2 0x2c043d084810ed9 0x14cc42d834d06b2 0x174c2d9846f0a02)) (q (w 0x56c0b2416d82da 0xd64145800b005a 0x136c561813f0a72 0x5b44e682c1039e) (w 0x2e2e9846f02d6 0x170c58181ad10c1 0x3428081711406 0xd34194402d8ba6))))))) (q (q (q (q (q (q (w 0x7ec3db8b2282b7 0x2c4e5802d139a 0x2e0c88037070a 0xb639884830f1d) (w 0x297434e883f0531 0x944514858508ba 0x6b600783b282db 0x15d40a080bd1591)) (q (w 0x11740e981d50d3a 0x7da05eca290b0a 0x55c0aa80bd01ba 0x2c743898469029a) (w 0x10cc2bf802d02da 0x2c22e8a2904a2 0xdbc2c2822f001a 0x2e0c8803708de))) (q (q (w 0x2c36a81fb0151 0x1f0c3cb402d9162 0x2e117802d0016 0x1f72016c22f0e71) (w 0x2a62c184330912 0x2f62c0840f1041 0x1cea06ec4971415 0x91a0b6c22f0a3e)) (q (w 0x7143564191821e 0xa2e10e81908447 0x1aa214cc2cd0855 0xc0414742a180d6) (w 0x20440f042dd85a2 0xeb61e7867083c3 0x100618f800b0f25 0x1006200873f0ec9)))) (q (q (q (w 0xe241b8837314bd 0xe04466443b871a 0x257c0bc449781c2 0x1366239893c82f3) (w 0xc260cb8309096d 0x174c1e386fd0739 0x63c4f58abe89b7 0x2afc15c88a48a93)) (q (w 0x1bf644381f48d53 0x1aa206ec56901b9 0x1a8c1ad834f031e 0xd6e1fb87f4869f) (w 0x1aa6156807114d9 0xd544c847018742 0x90415686710ca2 0xe8c1d0819d0702))) (q (q (w 0xbac1ed43a38d32 0x2604370471385c6 0x18541ad89808edb 0xd6e08988f1129e) (w 0x66c0cf86e90b4d 0x1fd4454824909a2 0x18b4322894f13ce 0x169c29e824e833f)) (q (w 0x1b840088396849f 0x118c4db8446872f 0x13ac38785830866 0x16dc29e80a08b4f) (w 0x10dc2b685a70cee 0x23b403f86dd0dae 0x169e375833d0dde 0x1b6c375833d0fa1))))) (q (q (q (q (w 0x1bba33bc6e1072e 0x118437041118222 0x17a432084ce88c3 0x44421b84610142) (w 0x1b5c37386770a32 0xe5c36d83150dba 0x26c370807f11da 0x25c4998a5e8223)) (q (w 0x5440ee8a5e88c3 0x10b423081f903ea 0x15b4556844708f6 0x1b8c3e3825f0936) (w 0x1b9c41d8389070e 0x224437686dd0d72 0x8ca230c5190dde 0xb141638335003e))) (q (q (w 0x115c46486e4899f 0x1f2a33bc14d0522 0x1b9c263847b05e6 0x1b6c44886ed0dae) (w 0x19dc37142f38a32 0x10ec17984f7099e 0x16dc0d1803f14be 0x14f41b981f303ea)) (q (w 0x1b7437384610a8a 0x23b41cb86db062a 0x26c37786e100fe 0x74c1ef42f38222) (w 0xac40a68abf03e6 0x169c231846509c2 0x160c219848b0ada 0x13dc275870f0dc6)))) (q (q (q (w 0x1bac34e833d1476 0x26c377811105e6 0x1fc18a86dd0d72 0x224437683970db6) (w 0x283c377409b8dc2 0x1b8404d86df167a 0x44639f86e08137 0x4820e9c119133d)) (q (w 0x1bc435c8417162e 0x1b8408886df0136 0x1b8442c86da8243 0x279c1ad42f38dd6) (w 0x1b9c17980110dde 0x1bac55286dd0dae 0x1b8408886df00fe 0x25cc4d38a8285e7))) (q (q (w 0xdf41d1825f01a6 0x1ae436b86e70946 0xf9c04d86f10b02 0x1094187832b0c2a) (w 0x1b7417981210dde 0x1b8408886df00fe 0x15541d4435b8eda 0x1bc42c083230106)) (q (w 0x1aac3b683e70136 0x222041c1110dbe 0x28743fa804f0332 0x1e40418abf0756) (w 0x225403280950d56 0x196c037811d03a2 0xc3c1ad86db067e 0x279c30a84250656)))))) (q (q (q (q (q (w 0xbcc09086ef1236 0x1b8436b86e70cea 0x1db404d86f10d72 0x44436f807f0dba) (w 0x4844cf86ee80cb 0xd9c377408380ca 0xcf436d80110113 0x19404186eb084a)) (q (w 0x136c032c4df0dc2 0x1b7c207839c8107 0x1bb404186dd0016 0x20e03285d31122) (w 0x1bbc59e841715d9 0x194041811f0e9e 0x2b1425f84f68107 0x1942eb85190a6a))) (q (q (w 0x26e37780110db6 0x26c275854b0649 0x1bbc1de86b715da 0x1941248705036e) (w 0x26e03f86dd0cea 0x1bb400883cd098d 0x1bbc04d80651122 0x20c378807f10da)) (q (w 0x46032811f0212 0x2cf437788ad048d 0x194084811f0022 0x2cf42eb86b48023) (w 0xffc0cf409b80ca 0x196c3ce82f7021e 0x1b6c44a86e51646 0xe9c14883230562)))) (q (q (q (w 0x146436b86e70742 0x20c37888910dda 0x2afc185810d037a 0x1d3c03283cf077e) (w 0x180a086c09b0dde 0x7e41ff81a3059e 0x16ac10a82210f62 0xc2c08680d30fca)) (q (w 0x1b5c1e783bf157e 0x1d3c2c6851900ca 0x1fc36e809b0dde 0x1b7a04dc0830de2) (w 0x20c378809b102a 0x2cf2008c6b90022 0x1ac2041c06507d2 0x8a420383ff0046))) (q (q (w 0x1b6c3de879d042e 0x4437586d70dce 0x2cf41bb409b8b1a 0x19436f800b0dba) (w 0x1baa086c8910dda 0x44632d80110446 0x103c1ce811f0e9d 0x48603286f1021a)) (q (w 0xa4400e875f0591 0x184450d88a50ca2 0x28c40ee81db0d46 0x7e40fa8aa10cb6) (w 0x1b6c34e84970446 0x103c36b86e70a56 0x1bc4086858100ca 0x224437680110dd6))))) (q (q (q (q (w 0xd841a7401d8656 0x1bc4086858100ca 0x6f4111865a837b 0x7600886eb003a) (w 0xa220c3c2eb030d 0x139c01a855f0892 0x5843d28b3b0976 0xc8c10181cd02be)) (q (w 0x2fc03b887d012a 0x152455f865100c6 0x48c3a783cf077e 0x44448807f092e) (w 0x4342c08065081e 0x44400e85a50de2 0x1bac304839c803b 0x1bbc00885cd081e))) (q (q (w 0x1bc4032810d003a 0x18e1e88064803b 0x18e03181210ddd 0x65407681630955) (w 0x97c43380a50562 0xf3c1c38389157e 0x224405c86dd0022 0x103c0ce88c7023e)) (q (w 0x157c1b6854f0b02 0x43400e80d3119a 0x18c2e680650de2 0x1b6c03286f1057a) (w 0x6741d688c680c7 0x194207869900c6 0x34c378810d0b02 0xc845764063803a)))) (q (q (q (w 0x22403286f10106 0x34c1d080630cea 0x1bc4086840f003a 0x5345b0401d80ca) (w 0x166c275870f03f2 0x7459e80651472 0xe82031c6ef0022 0x1bbc59e80650b36)) (q (w 0x2142031c06301a6 0x34c0fc40778a36 0x2d841d0814d0107 0x13ec38d408989d6) (w 0x4444886ed0d3a 0x255404440b9803a 0x18a044c063003a 0x22436f801d1162))) (q (q (w 0x4363f2801c8113 0x4434d808900c6 0x72031c01d00c6 0x34c47a4089967e) (w 0x16400f80ed0166 0x2940328675023e 0x2cc03b82c88167 0x1bac00e80630522)) (q (w 0xe411940b38022 0x20d40ed891903ea 0xb24162826710a2 0x2cc181812b00ee) (w 0x13cc31885f909ea 0x1b5c37380110dd6 0x18c148801d05ee 0x1b7436d809b07fe)))))))) (q (q (q (q (q (q (q (w 0x1e74044807f0556 0x1de00e845300c6 0x1b7c00586a10db9 0x1dc34e80b9054e) (w 0x4403288910dda 0x2bb203bc10d00c6 0x1dc3778b3d0562 0x16da032c06300ca)) (q (w 0x18c14884590a76 0x1f8c00e870f0dca 0x2244376801100ca 0x761918a928023) (w 0x13f400f847b0595 0xe344b3802308a2 0x92448f87f50c26 0x3640808a5f129e))) (q (q (w 0x16340c287e501aa 0x18e3ce83ff080e 0x76c0d188690fe9 0x18c0fa81f90a8a) (w 0x101c2c681850fca 0x1162031c79d07fe 0xf344b740658626 0x10444b74077877a)) (q (w 0x76c102407f8816 0x147c01640898b2a 0x1fd40dd8968805b 0x2ce0ac88be8137) (w 0x1d0a05cc0e30411 0x692086c7550802 0x68427c814f108a 0x53c48581a48223)))) (q (q (q (w 0x1d02090c1a109f2 0x188a095c51f045e 0x16b421e814f85f2 0x2c41c38225159a) (w 0x7542d588890a7a 0x58e0bd87f282b3 0x1a4c155829f0765 0x1604209819c8343)) (q (w 0x4ae095878e833b 0xca20d2c305096d 0x1d120dec2a5081a 0x19f20e6c7570016) (w 0x1cea0edc67f0016 0xba20eec74b0016 0x5b43a5402b8056 0x8165ba874682db))) (q (q (w 0x1d22104c3c514a9 0xe0c00c402d805a 0x85e142800e842b 0x8740f4853f0471) (w 0xe9407489988453 0x11c155855f073e 0x8bc33f42678af6 0x130441b42858cfa)) (q (w 0xf3c1df800e8513 0x7861af81e0853f 0x21ca07ecb3101f9 0xbec16b42c98982) (w 0x1c0a167c2d508ce 0x1ed40f481ed01b2 0x26320f6c1d50006 0x1ed441680d3029a))))) (q (q (q (q (w 0xbde07183b285e7 0xbe639c80f30d05 0x1b0407c83d10fdd 0xbee44883c90b0a) (w 0x5400c81730de5 0x5ce1e683c9001e 0x1b3c24687bd100d 0x203417d831f043a)) (q (w 0xbdc06243038402 0x15ac5aa86ce85ef 0x80440683030022 0x7fc41180108607) (w 0x80440682fb063e 0x6ec01f8a988647 0x20b40fa81e903d6 0x75400182451542))) (q (q (w 0x1b1c11d8591043a 0x7fc00884870d96 0xc0c19188070ba2 0x203410082fb063e) (w 0xbdc07080c48477 0x157c07483a4818b 0x15ec02382ab1402 0x252c0538288808f)) (q (w 0x24bc44840e98982 0x91217bc23b0513 0xbdc18f42fb8336 0xc7e08988588607) (w 0xc8e100823b0d7e 0xd3e35f82650d81 0x168c10083230d9d 0xf5c33f43238606)))) (q (q (q (w 0xd864f9867286b7 0x44100823b07ae 0xbdc10086d303fe 0x106c1338b5e83ff) (w 0x8042d181ff0476 0x99e18183230926 0x7fc5af80470411 0xc0c1338071000a)) (q (w 0x1619184930402 0x1410083610475 0x2b9c12c40059122 0x2c2c25d4047853e) (w 0xd1c3888b1e83ff 0x3c2ce423b86a6 0xa7e56886d284cf 0x1460228051059d))) (q (q (w 0xefc0d6c0150359 0x6b2167c3cf15ce 0x105441741ad8032 0x5413342f78a1a) (w 0x6b2181c21504cf 0x54a191c3c507b2 0xf4c0d643618422 0x66456e43678782)) (q (w 0x666229814d02a6 0x6b20f1c1e30429 0x2b84167421586a6 0x7ec00843538ba2) (w 0x5ac25b89e283f7 0xa3c42f84e90356 0x97c5a041ab86be 0x47c1f1436d91d2)))))) (q (q (q (q (q (w 0xdde17582e30856 0x22921bec5790d89 0x1458343838afa 0xe761e78a54872f) (w 0xde45ac43a3877e 0xc8441743a98afa 0xeae2c084150f4a 0x1f21efc48f1431)) (q (w 0x14368407d854a 0x123c34443e38d92 0x294423584308817 0x293a21ec379104a) (w 0x276c13a843d008a 0xde4482858114aa 0xa7c3de40458e32 0x19cc14f879884eb))) (q (q (w 0x11661e483cb087b 0x11860ea888b0ce5 0x42235c8dd0ce5 0xf3452a40cd819a) (w 0x121a246c8b5090f 0x1c342df4493882e 0xa2436944b78a12 0x30606080108513)) (q (w 0xee617584130771 0x12ee3c2851f0e79 0x291c3d184571071 0x3260648010898f) (w 0x420f8c1f10021 0x15dc00844cf8ae2 0x137e2ba801089b7 0x420efc1df0021)))) (q (q (q (w 0x504008422b8456 0x51e0a380108283 0x522101c1e50405 0x7940a5414983ca) (w 0x5be0f2816e8297 0x4211ac2350021 0x224c00842318462 0x13a6461801089c3)) (q (w 0x42116c22d0021 0x28c00840cf819e 0x13ce4c480108147 0x138a27acac70021) (w 0x6a400844e383ca 0x13e62f680108353 0x12ba134c1e504d1 0x79425944af83ca))) (q (q (w 0x7960f287048967 0x229a008cad30021 0x7ba136c26d1016 0x15920f7c0b115e6) (w 0x85227dc5a103be 0x83c0f84215868e 0x77c11581f089fb 0xaac50b81a083bf)) (q (w 0x2d842e285c68343 0xe844ff850d092a 0x160c1cf855f0ab6 0xde4482422b8556) (w 0x14ae2038a668a13 0x95a18dc31b0f2d 0x17843bc4549801a 0x152e3be877f0ed2))))) (q (q (q (q (w 0xc6e3ba831b0f21 0xeec00c80e1074d 0x12405d4555878e 0x1dc413d82df05a6) (w 0x1e343ca87930bc2 0x1596284800d06f2 0xae16980490055 0x1261bc827b05be)) (q (w 0xc6a015c3910055 0x12428485651472 0x2cec1c9825f001a 0x6f4275854b06f2) (w 0xe4c13e83b30096 0x34c59d80490056 0x14241d3840d08be 0x6b410a86710752))) (q (q (w 0xeec1e48379001a 0xba2024c555078e 0x2cec1bc802b0f8a 0x10344f5800d054a) (w 0xae024835f0aaa 0x95c16884a3018d 0x54096800f04b2 0x1554024835f0056)) (q (w 0x19c2015c3bb078e 0x1eb2024c3bd079a 0x231c4668291140a 0x16f2025c5d3081e) (w 0x31e2c0859f0826 0xa62096c22f0801 0x3fc0fa41bd881e 0x197407380f481ff)))) (q (q (q (w 0xcc0f881df0aae 0x13a44be89830062 0x136c06683c306f2 0x2fc05b82e48063) (w 0x2b5410c81528067 0xd6c3aa40cd8fd2 0x18b207ac21d0436 0x1094210833507da)) (q (w 0x9f6100875283bf 0xa6610e86f710ed 0x139a18dc1a31059 0x30c16f435b8b5e) (w 0x113c0cb80348187 0xf2c3b24035828a 0x80a0a2c21d0d3e 0x2c5413d82d9093a))) (q (q (w 0x65e00682b30482 0x51c27c835b03e1 0x2ec12c8035032e 0x158c2b982e30552) (w 0xb6424c82d30abe 0x9ec159800d0482 0x2ee4cf8672806b 0xf4c07680110212)) (q (w 0x99c58a80c907aa 0xd415d805306f6 0xb4c16c848906f2 0xacc006824104f6) (w 0x63404881248023 0xc14076844f0292 0xe641c783d5078e 0xde415d804f00a6))))))) (q (q (q (q (q (q (w 0x9ec16982d90912 0x44183800d0482 0xdec01a82670ae6 0x4658a855f0566) (w 0x1b4201ac2fd07c1 0x274c3314053893a 0x99c1a586c5107a 0x8ec195837905fa)) (q (w 0xacc1bd800d0022 0x49611388888123 0xb5417f831904cd 0x9ec2b9849f0fb6) (w 0x34120837b0abe 0x4604880110566 0xbf41b583fb0c41 0x19fc09287548123))) (q (q (w 0x1a3c1a181168293 0x1b14230878f0cde 0x24416982a906ce 0x1c4447f81ac8123) (w 0x17c13d83bb078e 0x440fe82b30766 0xd2c47f41178ae6 0x4241f98420831b)) (q (w 0xb4c027802e832f 0x52436281970386 0x294048818d06ce 0x1224508402f80be) (w 0xd9c1d880348123 0xab403e83a105a6 0xbc03ec05f01c6 0x23409f807a805f)))) (q (q (q (w 0x5d410681c902ca 0x17740b7818701d6 0xec41db83b50ac2 0x13c1b58b47032a) (w 0x188417e803500aa 0x127c2e78b1505aa 0x13840068585005e 0x1f402f809105be)) (q (w 0x7f415983b3022e 0x9ec00880c30ae6 0x61c13c8794805f 0x17743c6877b0f26) (w 0xd45a383b10402 0x127c2e78b1505fa 0x45c03e805f0122 0x15cc0fe82b30766))) (q (q (w 0xbc13d80110186 0x1a340928792806b 0xc641b380a51686 0x9ec06182df09c2) (w 0xb52027c011005e 0xbc02f804f00a6 0x15cc0fe82b30766 0x13e01a827b0022)) (q (w 0xd4027805305b1 0xacc1d9805f005e 0x442b981fd04f6 0xb4402f8258805f) (w 0x45442e403585b2 0x13e35786810cca 0x10dc0278a2b0849 0x30c2708385057a))))) (q (q (q (q (w 0xf041b1835f0656 0xd41a482fd002a 0x34159857303fa 0x17c01784990022) (w 0x1d4271404f84f6 0xbbc12e82d507c2 0xbf41af804f04b2 0x7f40178499006a)) (q (w 0xacc00884e10186 0x4613d8573001a 0x112a017c3c90409 0x2ec3694035937e) (w 0x13e36286730232 0x2baa029c41b01ee 0x27c362405588b2 0x1ee10e845900bf))) (q (q (w 0x1f62c087a90da9 0x33c08989470061 0x38c0708431050e 0x13a41bc84590d8a) (w 0x1972018c0550d86 0xf0c52a803100fa 0x32441284590d8a 0x136c02a86c306f2)) (q (w 0x28843dd403180f6 0x1ef41d8853f0daa 0xc414f89610b56 0x1ec26d80c90b4a) (w 0x154361837908b2 0xc41eb86d28063 0x1f620b84d480f7 0x1164046c1070d89)))) (q (q (q (w 0xfdc1f688b88123 0x1b5403e86cf1052 0x1aec3658a9d0122 0xc436980550d86) (w 0x116436281190d7e 0x19c203dc07b0ce6 0x15bc34a80450782 0x1ec01886d307a6)) (q (w 0x1b52018c0550d86 0x1b52018c0310122 0x18b43e74045938e 0x1ee4d787f480ab) (w 0x1b0400583970da1 0x604418407d8062 0x2ba402083888123 0x2c36280530532))) (q (q (w 0x1b0c5af812d06de 0xc436080050da2 0x14e3f286d48083 0x90c25f884d10ed) (w 0xcf452284250a46 0x14c28086cf08ba 0x1afc219829909be 0xc436086d3000a)) (q (w 0x63c15c405389d6 0xb1205dc57d0706 0x922061c261066a 0x91a067c11b037e) (w 0x9e436740eb8306 0xffc20382e0822f 0x14ec312808e824b 0x4fe4af85b702d2)))))) (q (q (q (q (q (w 0x288a0a4c113033d 0xe341b9829b003e 0xcd406181d30596 0x1b3a0b4c2610142) (w 0x1f435f416f863e 0x1417580ba82eb 0xc9407381bc8177 0xe7a0c1c3e90b9a)) (q (w 0x14d42a8855b0642 0x71436788bb09ae 0x48c32c8249036e 0x295420681090852) (w 0x2c36183cd077a 0x1eca091c0310d82 0x195c36786590bee 0xef452a8123091a))) (q (q (w 0x1b0400586c3079a 0x53446541238062 0x28e40fc86c909d6 0x1b0c1d080d30416) (w 0xc436086d50016 0xac41b286c8830f 0x1b3c22e81870522 0x60c36a81230bae)) (q (w 0x2954206829d041e 0x11ac36983cd077a 0x2d0c368800b0d86 0x48e01886c10ce6) (w 0x1b0435d86cb00c5 0x45c36440638062 0x18c368800501ba 0x48c1e886d30d7e)))) (q (q (q (w 0x97c0a3844a80c7 0x20d403d8973043a 0x234c27884bf0992 0x1b2c32c85f70682) (w 0x1b04011891b0d76 0x51c0f840238062 0x2cec5b5823100f7 0x21f400e80850406)) (q (w 0x1a5436484ab0046 0x275c18583d10da6 0x10344f584970862 0x117436786d1084e) (w 0x29540de85d10ba6 0x1b5408f83cf077e 0x48c03e86c300c6 0x6bc194401d8d7e))) (q (q (w 0x2d9c286846d0166 0x109c00e84330562 0x16040de85d10ba6 0x103403189eb0daa) (w 0x1afc08f807d0d86 0x48c1e783bf14aa 0x20b401f87b4803b 0x107c0dd84b88047)) (q (w 0x17a4323832d09a2 0x4f42ff86070bc6 0x2b340508acb08de 0x14f42c785910532) (w 0x2c410e84370b56 0x14fc112403f90ae 0x1b2c10e85ab007e 0x1afc01886c10d76))))) (q (q (q (q (w 0x17a01fc01d0d8a 0x5bc35f405f803a 0x10c2031c01d0d8a 0x2ca453283b70146) (w 0x113402983db028e 0x1b14031848505e2 0x7401885a50e26 0x14e219803f09be)) (q (w 0xb9c140830101f9 0x15fc446804080fb 0x18c02984850b06 0x30402f820f00fa) (w 0xfc4378659023a 0x169417386c50d7e 0x25a2020c031003a 0xfac13c818502d2))) (q (q (w 0x163442883150b72 0x1b2c2c086d500a7 0x1b0435f84370d76 0xc400e86c509de) (w 0xfb41fb814880bf 0x1b0435d86cb02d2 0x111a031c0311302 0x15645b283050602)) (q (w 0x14642ee84ab0b82 0x1b544c083e700c6 0x1b244e6805f00a6 0x10dc35d86cb0082) (w 0x1afc01f84df0e26 0xa2436880310d82 0xfe00e86c50b4a 0xfc36984f302dd)))) (q (q (q (w 0x10635f801d0d8a 0x22ec26b84b70459 0xcac19e86cf0b96 0x1043398119084a) (w 0x1afc00e86c50d2a 0x1b0c2c086d30b32 0xc4360803f025a 0xc407c86c08083)) (q (w 0x295420b816e80a7 0x14c33983c507b2 0x1afc00e86c50082 0xfc09686c30da6) (w 0x10ea01fc0310d82 0x74046404182f6 0xcea00ec03f0daa 0x92410f82131216))) (q (q (w 0x1aec36589f10c32 0x46421083f511ee 0x1b3c1f68618807f 0x109418780f90352) (w 0x19cc17381190842 0x7435d86950d96 0x1b0408386d50836 0x1ec21840538062)) (q (w 0x29542fe8b6b13d6 0xf6411a85810ce2 0xc434a8b5f078a 0x17e06084df003a) (w 0xfb4415809b049d 0x1b4c30a89e71236 0xf9c187841d00be 0xaf421b86bb0d96))))))))) (q (q (q (q (q (q (q (q (w 0x14c08386d5003a 0x1f5c4c080310d82 0x4b4237829880bf 0xc436086c309de) (w 0xf64338406380be 0x27e4369819d0742 0x1b5400e8695125e 0x18c02f8053020e)) (q (w 0x7c2029c98107ce 0x22c41be405f90d6 0x2c3688569093a 0x7401886c1025a) (w 0x1b12031c0530d8a 0x285a03dc0530746 0xe9c070843104fe 0x12452a807d868e))) (q (q (w 0x20434a83cd077a 0x18c36180530d8a 0x1f2042c43d003a 0xf3c1df807b0ce2) (w 0x18c3618081010a 0x1a5400e80530d8a 0x1b5427e87bc803b 0xb2436785d30406)) (q (w 0xb4c2c3825f129a 0x275c237843100d6 0x2cec16e80e116d6 0xe9c20689eb07ca) (w 0x1b4c52a8671068e 0x1a541e883cf077e 0x47c00e86c70062 0x249c56589c880a7)))) (q (q (q (w 0x44c260898f122a 0x8ac0338a5480c7 0x26ec1f38659018a 0x1c6436786950842) (w 0xd5409740678556 0x251420a855f0d9a 0xaac4a98719115e 0x2b6443b406b891e)) (q (w 0x23a03dc21d1596 0x1894324807d89fe 0xccc0dc88f10c1a 0x2abc217842512b6) (w 0x41c36a806b0d92 0xc436086bb0d96 0xaf41ca801d0d8e 0x162414440858a32))) (q (q (w 0x21604286d1011b 0x144443c823704a9 0x1a542e4801711d6 0xc8c152857d003a) (w 0x11402986c50512 0x14c36280050d92 0xa9416e40458d9e 0x19c36984a70646)) (q (w 0x1b54212832b00c6 0x1143688107047e 0x1b0435d86cb0226 0x1b1400e86c70062) (w 0xd12022c6cf00a6 0x10944ad831111e2 0x1b0435d86cb155e 0x1b1c364842f0062))))) (q (q (q (q (w 0x1ac36a4063803a 0x44c042810700c6 0x2343688519057a 0x14c362804500c7) (w 0x19c42838016808b 0x8ac253828e802f 0xa94171801d0062 0x8fc23883e280a7)) (q (w 0x1ae367801d0d8e 0x149c0dd897314cd 0x17aa042c95f0a46 0x8442a89c30156) (w 0x118c300842d13c2 0x5dc2c186250c56 0x21427584ed0d92 0xb2c162803d0522))) (q (q (w 0xe5401886c10d76 0x21600e86c708fe 0xf401283731445 0x215441d8273058a) (w 0xf44362833d11ce 0xc41a780f70d82 0x7436386bf08fe 0x2a9c481805a811b)) (q (w 0x5ec00486310be2 0x11fc4b988550156 0xcf4162803d0986 0x2c4136409b88fe) (w 0x1b14473809b0143 0x1304369808d07a2 0x1b041a786bb0d96 0x11435f847f0062)))) (q (q (q (w 0x1b0427b801d0d8e 0x11435f847f0062 0x822046c01d0d8e 0xa24051c41707b2) (w 0x1b3a059c08d0d9e 0x702051c08d0146 0x4ec2ff85e9154e 0xe341398221004a)) (q (w 0x1b4c03d8877135a 0x1b4458189730146 0xd3c35d86cb0166 0x11435f801d0d8e) (w 0x2692051c0310d82 0xe34170802503ce 0x132c266827312e6 0x21443de83151606))) (q (q (w 0x1b2c36982890da2 0x74363834f0d76 0x2ce01886c10d7e 0x17fc165803d0bbd) (w 0x249409d895b0186 0x62c01ec02506e6 0x212c18a82731076 0x3062d2838d12e6)) (q (w 0x304061ca7504e5 0x24944ad87d08183 0x197c09b884b062a 0x7436389730d76) (w 0x20ea06ec0310d82 0x212c18a838d007a 0x9cc0c485a512e6 0x2c0c06080dd09ee)))))) (q (q (q (q (q (w 0x74363834f0d76 0xc436086bf011a 0x28c36a80b30b4a 0xd3c221403d808a) (w 0x1b1c23a842f0062 0x1b2402286bf003a 0x30601e86d1000a 0x12fc2d8855d00bd)) (q (w 0x1b041a7823516b6 0x23436785d50062 0x1b1c23a80b30ace 0x1b2402286bf003a) (w 0x1b5401e86d1000a 0x178a02fc1350146 0x19144c289b31282 0x3760ea84d30c82))) (q (q (w 0x1b2c06e83350fa1 0x1436485a50d76 0x17c09b8b5b0daa 0x2cc01886c10182) (w 0x743638475011a 0x1436480450d7e 0x28c36a803d0da2 0x17e1de848c807b)) (q (w 0x28e36985d7023e 0x1b4a059c1291529 0xc436089ad07a2 0xf4362801d0d8e) (w 0x2c0c23a83e28183 0x37635f801d0d8e 0x1b3c2ec88b50739 0x1b1402280bb011a)))) (q (q (q (w 0xf4362811f007a 0x8741b889248177 0x249207ec8e90716 0x79c1c3837110ea) (w 0xe3207ec18901fa 0xb8430389c3004a 0xff409980fd12e6 0x10bc05d86d109b2)) (q (w 0x1afc36086bb0d96 0x743638031069e 0x30402280dd011a 0x45e15180fa8177) (w 0x18944e180010042 0xdc4170860d0c0e 0x3ea000c54113c2 0x7da091c2cb061a))) (q (q (w 0x17fc2ef80390076 0x409180210276 0xdcc4f0843f0312 0x1aec36585450a82) (w 0xd3c35f83950d82 0x30400e86c70062 0x2ec36480050da2 0x1b041c3804501ba)) (q (w 0x743638031069e 0x87443b4001808a 0xc41a786c10073 0x4022801d0d8e) (w 0x1b1404686cf0146 0xbb40d54001807a 0x295400285d90942 0xefc1e7801d0062))))) (q (q (q (q (w 0x1b0400586d116be 0xf600086c30062 0x11600081750d85 0x1b5420289c50259) (w 0xf4367811f06a6 0x1b4400286c9008a 0x1b0400086c30016 0x43618aeb0062)) (q (w 0x1b4452e88908003 0x4b4117804f0016 0x433980310d82 0x130414f85ac800b) (w 0x1160008b04807b 0x1b0c1de83a7090d 0x1b0c02f80e7000a 0x9d4369404f800a))) (q (q (w 0x16aa027c001009e 0x4369829f0f5e 0xef4249408d81a6 0x2abc217804b011a) (w 0x1b5420789530d92 0x1b0c00e86c7009e 0x12e02286d1000a 0x13ec43283cd0605)) (q (w 0x13d42808709086a 0x16042f983e9099e 0xa7c43b404f881e 0x1b545a5804f0da6) (w 0x1436180010ce6 0x1b0400e86c7069e 0x16c2027c04b0062 0x13dc25f80e70fbe)))) (q (q (q (w 0x17c0848247041e 0x23443698b4b099e 0x1afc1a780dd009e 0x1b0400e86c70096) (w 0x1b0c00086730062 0x74c492404b800a 0xcd413989730312 0x37427b8425065a)) (q (w 0x1b1c35d86bf069e 0x46401886c1003a 0x1b0a027c0010ce6 0x13e027800500c6) (w 0x13c362405f8a32 0x1b52025c5190096 0x174c369829f0f7a 0x12e02580010bae))) (q (q (w 0x12e025805f0d89 0x97c1488af71095 0x1b2425382d914fe 0x7436380310d82) (w 0x1ac022832b0d9e 0x1b52027c0710096 0x19640278067007e 0x109419e83430d7e)) (q (w 0x1b0c00086730232 0xfe02586cf000a 0x241c276831302f1 0x10bc3ff84c51152) (w 0x1400e86c70d96 0x1b44025806b0d9e 0x6ec295404f808a 0x25cc42587a30426))))))) (q (q (q (q (q (q (w 0x97c1238a6b070e 0x1b2451b82150342 0x7436386bb009e 0x433980310d82) (w 0xfc36282bd0d9e 0x12c03580050d86 0x13e00086730216 0x74363803d0da5)) (q (w 0x602586cf0002 0x14361831d00a5 0xef40b9804b008a 0x1b54207800107d2) (w 0xfc36286cf009e 0xf602580050d86 0x1b3c1de818302e5 0xfc362804b0002))) (q (q (w 0x16da027c0050d86 0xe1c27b853d0a36 0x12b4367830b010a 0x1afc025806b069e) (w 0x1b0400e86c7007a 0x1b5400286c30062 0x5ca002c045009e 0x4002801d877a)) (q (w 0x12c367803f0d8a 0x1620486bc8003 0xc6395895d0ed5 0xf60fd87b704f9) (w 0x99401fc3c90e69 0x19fc1eb8734808b 0x2bd2025c81910aa 0x91c122810f1272)))) (q (q (q (w 0x2ac32380090be2 0x79c1e487350252 0x13641fe81390096 0xc21782f5008a) (w 0x12040fd81d50b4a 0x3ea004c03d005a 0x182a01dc03b0086 0x30c001803b05f6)) (q (w 0x11405080ab105a 0x8c0a940458902 0x66c011860a8097 0x25c3da404f848a) (w 0x116022803e80a7 0x11440c83d10cfd 0xf401681fb03aa 0xdd40e340098012))) (q (q (w 0x35c05a861b022a 0x1bf412382451556 0x26cc3c382971326 0x1be4004402d8006) (w 0x2600081fb03aa 0x16a201ec87102d9 0x8bc28f8b090e2a 0xc0ea8ad4808b)) (q (w 0xf6022803c80bf 0x11607187eb0e5d 0x2031c8fb0b61 0x19e21985731582) (w 0xe82035c49b0001 0x9bc0ef4071875a 0x103c0b88000810b 0x1d141178756811b))))) (q (q (q (q (w 0x28e1558b32812f 0x19fa037c06f0001 0x8b205ac3d10216 0x6dc29a80f90a16) (w 0x1dc33f834d0496 0x175c26b86a507a2 0x2d41e48735041e 0x2ee4718534816b)) (q (w 0x22ec03b83ef0001 0x198a05ac5d7016a 0x6dc36181d10d5a 0x14dc281816c8183) (w 0x2061c46f08e6 0x140c29b80d78922 0x3762eb834d0182 0x1c8c071c4a30001))) (q (q (w 0x30406184bf16b6 0x3740b685d7069a 0x2d43a48b4d0ea6 0x1bec039872281cf) (w 0x36c0004073885e 0x2ec29e859300e6 0xc2c2d2851901ce 0x175c1a680c10186)) (q (w 0x2d343a980dd02da 0x25b2039c0b50e92 0x13642c9808f04d6 0x13ac25f85b716b6) (w 0x10bc03985370a72 0x30406180dd02da 0x1d4c2eb86fb0e9a 0xc2c05a8749169a)))) (q (q (q (w 0xb0c2974073869a 0x23e251834d0bae 0x23c25f892d087d 0x119a047c0b50e92) (w 0x5b415385030126 0x128c0478543085e 0x1c8a047c0b50e92 0x2049c0b50012)) (q (w 0x1c540b68473011e 0x2d3c05a874900ee 0x1cc01f408f8126 0xfe047875700ee) (w 0x202ec05d0001 0x504000407382ae 0x23e056851280ef 0x1cca049c3e7083d))) (q (q (w 0x21d43ba87451076 0x55400040ad8f7a 0x1d6414987748177 0x36e10080008187) (w 0x3763ca8b21006d 0x23e1ca8693011d 0xecc12b82590805 0x1d64240872481cf)) (q (w 0x45644d88a08217 0x4a61d8830512dd 0x8c012c0251659 0x44c327413b8f6a) (w 0x32e08980ca827b 0x29ec3fa88ef1379 0xb6a0a0c1130432 0x1d407341478936)))))) (q (q (q (q (q (w 0x5260b2800081cf 0x18da0aac06b0765 0x36c35e41318262 0x152409884e082af) (w 0x2098c00d04b6 0x152412e83b3028e 0x39e073800082cb 0xb941778b01001a)) (q (w 0x5be006816985d2 0x120400081470c5d 0x51e2a4825d0766 0xe2a0b2c1650c6d) (w 0x1114516824703ce 0x268c31689250c8a 0x258c1328973153a 0x18bc09e817183aa))) (q (q (w 0x93430e801302ca 0x5bc0a381310c6a 0x6a09ec41b0c6e 0x4f432780f907a2) (w 0x55c31b81310c6a 0x3417482e505de 0x4f609684ba8263 0x1fa0a3c35f0429)) (q (w 0x12d4257407f881e 0x5962bf82f682af 0x11a0b7c5810771 0x1054115404796de) (w 0x5d62b6855282e7 0x13da062c00d0189 0x94c04c41778902 0x3de07b81e48133)))) (q (q (q (w 0x48a0b3c16703ad 0x73c00041238902 0x60e245800082f3 0x20c2c4950001) (w 0x72c000418783a2 0x5860b080008313 0x203ac0750001 0x184000406980d2)) (q (w 0x5760ae800080c3 0x20a1c1430001 0x57c000406d80da 0x60fd800082bf) (w 0x20c1d241318262 0x189a041c25b04b2 0x62e0fc879d01a6 0x62c31d85810105))) (q (q (w 0x1132041c2e90262 0xe7a03bc4df00ee 0x62e1ca858100fe 0x9643ce83e708a9) (w 0x9742a4815500ee 0x27e41d2418d8262 0x9742a480770b02 0x106412c825b02aa)) (q (w 0x106c17482ef16da 0x1604428863a831f 0x4c422384bf031e 0x63e0aa825d0a92) (w 0x63c2b982990c69 0x15240aa80770262 0x62c31d407784ba 0xb9412d8259031a))))) (q (q (q (q (w 0xb5203bc0770c9e 0x62e071815580ea 0x13a41e580f70035 0x2ca0c6c1310a92) (w 0x20c02182e10466 0x2a5c05080fb0246 0x93430e80011262 0x99424082bd0262)) (q (w 0x10e03b862f02d2 0x1bd44c180931675 0x292419f8a250036 0x9640218635031a) (w 0xba417782e504b6 0x16403b8169057a 0x1ac2b9844c8087 0x10c016863e80b3))) (q (q (w 0x1d403786330ca6 0x4e40f9814d0292 0x11cc40f89631062 0x15241c280590c5e) (w 0x8741d9800d04ba 0x1c5c00081d50262 0x4cc07e402d81b6 0x16b421789310087)) (q (w 0x5a4418862f04ca 0x93401b863f00ee 0x20e098821d0026 0x18d4041847b02b1) (w 0x36c38b821d005a 0x3409880130002 0xb614c862e8027 0x4ca041c21d0261)))) (q (q (q (w 0x24642c787f5014e 0x98c30e824d0a8e 0x4dc098847b085e 0x4c40ea883110ea) (w 0x24c18d899a8127 0x39c319847b0106 0x1cfc31f4083885e 0x193c2a4808309d2)) (q (w 0x4d425f82288107 0x15cc0358059088e 0x4c412e85490766 0x20c559864a80b3) (w 0x24e12c825d0766 0x29e2c18a8d0c7d 0x183c2da86050c7d 0x974053846309d6))) (q (q (w 0x29e098858d04b2 0x5ac0c4814b0025 0x192c17483b30a2e 0x4c2ed885e8027) (w 0xecc049863b014e 0x18bc09885850b4a 0x106c172836900b2 0x194c19f82bd05d2)) (q (w 0x106c041864a8027 0x14e2041c0590c5e 0xcac04a83090bb6 0x1f6400d811d014e) (w 0x4c31d818700de 0xecc04180d70126 0x16431785850b4a 0x6a009c1310836)))))))) (q (q (q (q (q (q (w 0x193c09883cb11ba 0x9640c586330026 0x4e1d9800d0a92 0x324006825b0725) (w 0x4e2a4801309b6 0x9cc43b81e710a9 0x1dc317848104ca 0x5a200dc13102d2)) (q (w 0x6c31f80370902 0x4c31a8001001a 0x18fc01b846f005a 0x4c31a81310036) (w 0x1c5a009c00d0002 0x812009c01301b6 0x25e200dc395007a 0x6240be402d86be))) (q (q (w 0x14a4397405982f2 0x1de17582e30d66 0xb5a041c07501d9 0x12049c07501c6) (w 0x60c2244005881a 0x2a7a053c5730866 0x88c33240b38432 0x27e404140e7823a)) (q (w 0x1b4030801281fb 0x1861d288010702 0x1b6157807308cd 0x60c21981431109) (w 0x4ce0c380ca8263 0x4de13b84990a59 0x1a9c5248671161d 0x5a60c3835c8297)))) (q (q (q (w 0x9e01480270fe5 0x1e6a014c0cb0491 0x2065c0d113d2 0xc645ae40d18f6e) (w 0xf141ec8a4882d7 0x1d9410284170d02 0x3e42f3873682f3 0x1d94102841702f2)) (q (w 0x38c280806c82f3 0x141c16685368313 0x35c05d85048317 0x21e410380628177) (w 0x4140094063847a 0x4161c087d30482 0x3c00a80190025 0x561e683bd001f))) (q (q (w 0x27ac5b081af010d 0x1034158815b142a 0x21e0b280148033 0x6cc2cc810500c5) (w 0x5419383ab059a 0x1242078b3b07d2 0xdda031c4bd001a 0x2f40034105869a)) (q (w 0x4a003c581081e 0x2ad2040c6d90102 0x2bc082868f079e 0x216c0d340af8e86) (w 0x1a05ec5010b16 0xde459b85c30642 0x23c402a415b881e 0x596089826f153a))))) (q (q (q (q (w 0x17602e80690025 0x1d1a034c78b0e55 0x29ec17040d181a2 0x26cc04f88f104de) (w 0x63654e81d50006 0xc0c681650ef1 0x636108814082cb 0x91c4d9833911e2)) (q (w 0xc0b287290e5a 0x44c128806903aa 0x63e013838c82cb 0x148416541958162) (w 0x2d2413281230b2e 0x16c0b38a77048a 0x17fc30887cf15ae 0x177c2f284510bde))) (q (q (w 0x5443da80b301aa 0x26cc001882d0446 0x49a091c1d5032a 0x2cc10e845b01aa) (w 0x20b409181510f6a 0x1cdc3ad87250ec2 0x75400181650eba 0x3a0b2c00104a2)) (q (w 0x1bc08e816786ba 0x1a0c33383c5030e 0xc28c803102e2 0x1c720cac4170b4a) (w 0x6520cbc5cb00d6 0x65607c819710de 0x67e1e283d9001d 0x3e420b81950cf6)))) (q (q (q (w 0x1c8c0b88748832b 0xdc0018519032a 0x40cb80310b4a 0x61c0378166832b) (w 0x27c0428ad682cf 0x1e14398877d1366 0x400181d510ba 0x2160898165032a)) (q (w 0x1e120b3c3c502cd 0x3bc0ec415782ae 0xa6400040ef8582 0x11bc16080ef0c3e) (w 0x24f2042c165010a 0x92415f82111252 0x6c427587c9048e 0x2a74212842107ce))) (q (q (w 0x169428c81970e72 0x3be23d81d51366 0x46433081670cf9 0x105c07781090236) (w 0x1cec39081650002 0x24bc00040ef810a 0x3be04280ef0e86 0x214077873f0e69)) (q (w 0x20b40a8805e810b 0x2ac10e843700bf 0x10c5a440ef90ae 0x1d6413289ad085e) (w 0x14640bc833701de 0x1d6c000847b0dfe 0x59404287370e4a 0x6f40c9868a8087)))))) (q (q (q (q (w 0x2162e6844107a2 0x2143c787850245 0x48a042c0f904a2 0x94404287510e9a) (w 0x206a042c0430016 0x1df41e8868509ba 0x3b2042c043010a 0x217408480ef93f2)) (q (w 0x125c02e8857014a 0x46e055805e8233 0x1d440ee839b10ae 0x10c005821d0232) (w 0x2940774085810a 0x2932091c05d103e 0x596398841b01f2 0x1c8c24b811f0245))) (q (q (w 0x87452e867b0016 0x4021808502ca 0x27e444f80ec810b 0x125c02e881f014a) (w 0x86c427874281db 0x21400080ed043a 0xf439a40ed8086 0x8e428e89368247)) (q (w 0x32c29e854114f2 0x1cec39a81230e86 0x32e39082510e82 0x32c10e803d0e85) (w 0x10c00087210e6a 0x5201ec08501da 0x174c0b780af0be6 0xf440f8581081e)))) (q (q (w 0xfc08640858086 0x10c005803d010a 0x2be20b8014810b 0x5bc08283cf001d) (w 0x1a7c065c40f0ba6 0x10c01e8085015e 0x2d605a8008810b 0xf40428723021a)) (w 0x42c0430016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,52),(1,67),(2,9150598493086072537208),(3,77077507516134644034158792),(4,1139536065151549513),(5,123703179010133),(6,163),(7,14631420108),(8,15369674953),(9,9798992004),(10,16980385998),(11,5192928280800687553055973053112482),(12,77380144857963515193516239),(13,139094664077385),(14,139103322095729),(17,434183),(18,3099219652964123844614),(19,4630945797),(20,15033565232),(21,123709488275657),(22,72846340961486832418758792),(23,139102583955552),(24,1026930673384751189),(25,923326994590113926),(26,8560320682279046193212),(27,6980034645),(28,68725181546549),(29,4464566976134219358215),(30,9408920467960506155129),(31,1139543211977130070),(32,982956430863109539381197053958),(33,9408875428665697566841),(34,9150584977883774517320),(35,1013423179211972742),(36,9335065929424181977250),(37,32040297616816628411236391),(38,13825794191),(39,30830043640635890933579780),(40,70126220915305778919956615),(41,3556941843),(42,279806488733480985624857452576),(44,132503634845858),(46,1196169),(47,463925741227515922),(48,74357498163936528793387158),(49,77380661434356521273843913),(50,4058752127208774164559),(51,1085494519158972589),(52,1080973868913197153),(53,16175145189),(54,1071984270166794375),(55,1187977),(56,557140121105158536192842768534),(57,15503515783),(58,1646729),(59,74961592138863465278144584),(61,68726255427637),(62,498227553768943085896983434676336578854958),(63,1148541615004549206),(64,8892362091552159899794),(65,110511657238676),(66,631418941092492056732264734773),(67,9445881522747994808535),(68,69823015378970),(69,87970863448114),(70,9408924972110761877666),(71,8523364146483743998084),(72,32988906004525),(73,132505111437510),(75,1144053407936053374),(76,262472003489934794403223273493),(77,1260140484443277444373002236983234921211437060),(78,1085494519158989007),(79,794684),(80,55531041890309),(81,9408879932815282159817),(83,1062976521022120100),(84,1040457422434017446),(86,9371972926721148035132),(87,1148557009375469783),(89,7583735853),(90,9335137992516649533513),(92,127008023134343),(93,1108018014988288175),(94,5192928283823850728894325843427490),(96,132505513893974),(97,9371972933311506604117),(98,1080990919061856388),(99,1153061708313092311),(100,14295408692),(101,5172638443557242937248540293398685),(102,17614339997537664875038459615519064070),(103,6509928465),(104,15034138720),(107,16175145191),(109,249),(110,76775940166527386445865045),(113,16175145161),(115,1008894837754044512),(116,563012082808430652),(117,368672),(119,87970863448117),(120,1040453574143393942),(121,46732801359901),(122,963887424017506357),(123,8389042205),(124,5704687645),(125,4464566976134219612168),(126,110511657222197),(127,3355713563),(129,7932775561465785286759),(131,1040481),(133,8412724213887370338400),(134,138552828133500),(136,572014334193319983),(138,9445818464106941358112),(139,54168495252367660237337110322134188038),(140,1148541614467031093),(141,3800479685880175829013),(144,69825900986415),(146,15053115179580162408514),(147,247607957346947703477347958790),(148,1067475721596289110),(149,131949717749847),(150,8322211925),(151,70126220901799928511668391),(152,127008962683013),(153,132506184982561),(155,1085493418036633736),(157,378331508240515093),(158,8322375767),(159,21103725760616665366321801554655821868),(160,18777495616067495038338685940212867118),(161,15369281669),(162,1135024210528673845),(163,123709689569481),(164,1044931881714614408),(165,4888635186366170635840295462305888),(167,33853944789817235360546820),(169,32040297616812779986280454),(170,127556839325892),(171,16912310325),(172,4612190468319729909813),(173,5192928282312287594472423474921662),(174,1908903),(175,1450149),(176,1908913),(177,14647097636781151256582),(180,8892253969423082332296),(181,9445818463005751959728),(182,139103657705574),(184,168798665334919406744258879086379856732192),(185,1148544913002586313),(186,9335137995816192082120),(187,544994935318421577),(188,9408924968255692210229),(189,14647097636781151133702),(190,102266259734690),(193,15638257893),(194,15638257865),(195,16174686353),(196,1148550411634417799),(197,77380661380308927027732656),(198,2292174757820739140422202873520174),(199,46732801114117),(200,491537),(203,9408979020804115931168),(204,345767763420896643920314199892274473918470),(206,140202431144086),(207,16980230301),(210,138554371768492),(214,131956026753228),(218,16040190086),(230,9371959417022582866041),(233,8389402653),(236,1148557009375502524),(237,8301998720048258031644),(238,8486515701484524347494),(240,633898146455049152787792527496),(241,74357940935334443680751763),(246,3911092578734896873490),(247,46733271146501),(255,8560302679977648242821),(258,139103255052384),(267,1031444175261311109),(273,925713),(274,68723033915437),(296,1080990367828877417),(301,950348591616016516),(308,9150490372056036835381),(312,32946918257610494450909188),(321,1040449725517078678),(322,1139528367697264668),(325,8389042193),(326,14610325736477352624144),(330,14610325736477352624161),(332,1044961016020639797),(336,905311496569012357),(347,77077913371533560258347208),(352,1035953272043544681),(359,131956496515229),(374,77078319244940828349309135),(377,8560329703775375245365),(380,8412670146501176369202),(397,7449518127),(399,7584096329),(401,139104328728733),(411,8389042212),(412,62128917159968),(432,262474118187642284387105824774),(438,70126146709430937800056852),(464,122060220711062),(467,1013428127551529110),(471,954848891298807869),(494,9371981942711529709673),(495,8892402627247341117606),(517,9408924972110761762992),(523,1148557009375387855),(540,4501496501875354517541),(552,1823994134176776196),(557,68727060865077),(559,1040455223410835663),(587,140202833797267),(594,14647097645578116833286),(596,1144046262788145295),(601,7181320245),(611,4685936918816468164647),(621,16443416628),(626,1108009218089869462),(627,1135039063399170220),(647,8486529217774857560160),(650,1144031411796680757),(655,16980287575),(665,1148550411634614491),(678,8892375595753301155976),(751,1751936540138848260),(754,1787965337157812228),(757,1842008532686258180),(762,1157564208629399648),(765,981897982155915292),(773,30830043577577798159613956),(776,1783483730447679532),(779,2271773491464582780496249394085892),(788,3318087),(792,14610298737421724516418),(796,1040453574143418569),(798,9298194966416557285481),(801,9408924972109151125557),(824,8043748802220925706402),(828,1085494518890438791),(841,127008023060627),(843,9298240003512342618217),(847,138548934582325),(852,64987179291709346206105745),(862,1117012568181407864),(896,67103315993876210384027793),(899,1134992876326527029),(901,1116979029250982008),(906,1148557008704381135),(907,1116972980930379896),(908,140202431144134),(911,9372026978707803414633),(915,1080990369707925609),(927,794711),(961,9371972920119112179817),(972,491549),(974,8523849822),(979,468430990793293846),(981,69827176570983),(986,434198),(987,712757),(988,5839167508),(1002,14026793057),(1010,8523849838),(1012,3689646084756466712582),(1017,3557064724),(1020,1108003719121911891),(1021,7933005284632488460420),(1022,1026930674324349033),(1023,69826572509278),(1024,1044947826982305928),(1033,8560329690577946796126),(1035,1040445326731427912),(1036,29140413816852),(1039,4026966036),(1041,8523849781),(1042,1098995421161300116),(1045,794672),(1046,434214),(1047,9445881522749001547998),(1048,4026966052),(1053,55531042127945),(1063,1139534415010627612),(1067,8389042196),(1070,8389042208),(1073,1139534406420504629),(1080,6912925769),(1083,68725181546556),(1084,1564845),(1085,382843355278901268),(1087,8523595827),(1095,4868332964281059952613237246247048),(1100,1368117),(1102,9003056068993060470893),(1103,1318972),(1104,9445818464106941358256),(1108,468430992873742368),(1113,4026769425),(1123,1148541614467629206),(1126,1148541614467727510),(1128,8523849757),(1131,9298185943824139755625),(1132,8892371098750475092104),(1134,1024029),(1135,1148550411634647206),(1136,434205),(1139,4169432588350818648072),(1144,6510305312),(1147,69825498669088),(1153,53332622778385),(1157,8523227183),(1160,563007134804353069),(1161,572025879736918069),(1169,69825296998447),(1175,8389402677),(1178,3837386691975785865248),(1186,9408924972110828986569),(1192,1148550411231879313),(1197,468429892288651341),(1199,8523726907),(1208,2576128491365168170659189658861612),(1210,1139547058992291960),(1212,8560329699926614810760),(1216,794718),(1226,70126110207819738898301060),(1241,6912622639),(1245,7584096273),(1246,53331683303456),(1251,69826572509281),(1260,1139543212379906212),(1268,6375833623),(1272,6510051357),(1273,6509994013),(1276,1237045),(1277,1108007568553951285),(1279,9408884439714182586569),(1281,9445881521099398504670),(1287,69827377766487),(1289,87970997764105),(1295,14966317166),(1296,1237042),(1299,139652338819167),(1300,1080989268317249641),(1303,123705862881296),(1304,508963937866604583),(1307,1040455223679312073),(1310,4464566973385440542788),(1311,139653010940110),(1317,77380587593335931865243849),(1318,1139520663330553884),(1326,68725181423645),(1328,9999654948),(1332,9999712309),(1335,8523595814),(1340,8389042224),(1341,1842030525804879918),(1342,572013783833829449),(1349,69827377856572),(1358,53331481927712),(1362,7583686688),(1372,47834259169287),(1381,8389492789),(1386,30225580730828577084424198),(1387,1819512527668027438),(1391,1117016416471720056),(1396,5839167556),(1405,8855464099249048592480),(1406,139644487000149),(1417,17046528094),(1420,9372026963314640625769),(1424,9371981927318366920809),(1426,1085487370991116421),(1427,1450044),(1435,1108007568553976006),(1459,9408884439714182652111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2544065828b0ca9 0xa32076ca5d0b4a 0x8c0c0817b0516 0x3b401e4105848a) (w 0x412076c0850086 0x26cc082c337043a 0x87428c81d5103e 0x3b40ee800b0df6)) (q (w 0x4021803d010a 0xebc459867c810b 0x198405787430196 0x214021803d12a2) (w 0xf44388734807b 0xf604287210e76 0xa6c06c81510f4d 0x8400f87f28087))) (q (q (w 0x67a00fc02711ce 0x1fe42594085882e 0xa840a080b70ff6 0x91c06982110106) (w 0x44c47883390f6a 0xc8a057c003001a 0x2fc3fd83a1082a 0x39600680e5016e)) (q (w 0x16040ea89b3015d 0x34c13440af807a 0x24bc3c787b501ca 0x2be2c2803d015e) (w 0x23c412386690319 0x26cc076c3390446 0x48e084800303aa 0x1844228817b031d)))) (q (q (q (w 0x91c06a821115ae 0x19ac06787b50046 0xc4d981230f02 0x2bc08e810903aa) (w 0x33e4fc8268815f 0x2a9407641238b0a 0x3940918109023a 0x2bc3bc892f0efa)) (q (w 0x91a057c003007a 0x44c4788339031a 0x1a2c34289b30d0e 0x2bc0ea800301f2) (w 0x215c0728764815f 0x1a0407380fd014a 0xf4057876101f2 0x4d45308082815f))) (q (q (w 0x1ed40a6814901a6 0x1d4415882d036e 0x4d40b1861081cf 0x91c0a681490422) (w 0x20b40db81bf0046 0x42408e866f1056 0x24bc3be89b301ce 0x55c0ea800300ea)) (q (w 0x1142073c0e3010a 0xbe406a8ad70142 0x65c3da8023048e 0x26cc497868f0226) (w 0xc07c86850d0e 0x2bc01e80e703aa 0x26cc082885681cf 0x1464073875b02f2))))) (q (q (q (q (w 0x2be0ea8003015e 0xce402a83311379 0x18a02ac8f10006 0x34c38040638b9a) (w 0x1e3c11187b50cde 0x3440f88570d3e 0x33a073c063081e 0x18c2c2868f023e)) (q (w 0x217408480ce80c7 0x39c05280630b0a 0xa2c383406381f2 0x24c08f8a2f0092) (w 0x18c1af85d30856 0x2bc207800d01f2 0x227c1344049807a 0x27e42c2881f014a))) (q (q (w 0x2be072808280c7 0x2bc08e82230cc1 0x8743a140af8e82 0x238433e8063015e) (w 0x2be024803d13f2 0x86c3a180850cf9 0xf40578063043a 0x44c02a40498092)) (q (w 0xdc031c74d00ab 0xdc3a380858ea2 0x1d4414c812c815f 0x5b414c877c819f) (w 0x11bc39380cf08ee 0x193403e40af815e 0x24d456b8a7b0c52 0x1d24089842f1152)))) (q (q (q (w 0x83c10e810d03b2 0x146415e85b3013e 0x1d343a5803d015e 0x1d2203ec0370e8e) (w 0x874096810d03b2 0x396239809f041e 0x1df403d82990ed1 0x1f406880e502da)) (q (w 0x12401e80af01c6 0x2be08f81da80fb 0x76a072c11b103d 0x86c08680e787a2) (w 0x39a072c0e5043a 0x39422d810d01f2 0x396005875103ba 0x4340f08a5d015d))) (q (q (w 0x2c03a803f0126 0x3942e980e306be 0xf6024807d007a 0x12403ec7b70e69) (w 0x3a01ec001007a 0x341e783bf002e 0x97c01a40178ba6 0x26c0bb403590ee)) (q (w 0x26e01880548093 0x1cb43b7811302e1 0x45a04dc0310136 0x17bc518805b065e) (w 0x17ac2ef860b0c56 0x88c01d87b501aa 0x1d8401dc0a1105a 0x26a02dc7250eb2)))))) (q (q (q (q (q (w 0x16c2378183125e 0x60c237839508a6 0x99402482ca80b7 0x16a00fc01f067a) (w 0xad40da40498006 0x136026846508d2 0x66c01180eb06c1 0x20b4089882b013e)) (q (w 0x1a404dc45300b7 0x1cac02a4069807a 0x1e0402d40af8906 0xf42298069015e) (w 0x57c2b6889c80d3 0x8740dd87650a4a 0x13ac09380cd111e 0x199423280d500de))) (q (q (w 0x53405987b50046 0x114c026882d0446 0x1c94241875d03aa 0x2d9c21984370ec2) (w 0x3e4340857f0866 0x13401d8758809b 0x1a439287610906 0xc01e84530092)) (q (w 0x4b4031403b872a 0x60c024c0cf0532 0x1d22026c03b007a 0xdc3918751003e) (w 0xc0268a290062 0x21200fc03b01a2 0x85c2264031806e 0xee466819d0a9e)))) (q (q (q (w 0xea026c5cd010d 0x103c062814313f2 0x18e01181268077 0x60c5b3803b003d) (w 0x1a3a01dc03d0866 0x3ba034c68308b6 0x3e4034811f017e 0x125c062804d00ba)) (q (w 0xe43c74069881e 0x1cb43b7804d04ca 0x7c01e803b00d2 0xf4414c810c8073) (w 0x3e40ed803d0306 0x43201dc039003e 0xec3a4800908b6 0x2c01c87230ea2))) (q (q (w 0x9fc047401f803e 0xaac0c2807502aa 0x6b201cc0a900e6 0x1d438c81731002) (w 0x7c01dc2ab030a 0x6140244069807a 0x1a400f80d1007a 0x2ac05882708093)) (q (w 0x1ee45748acb1572 0x1ce3a4812d06de 0x11f403d812b0ea1 0x344024803100e6) (w 0xc6034801f057a 0x7fc1c0805104b5 0x28dc15580a3118e 0x3cc16781da8093))))) (q (q (q (q (w 0x12421989ff03aa 0xf400f81850062 0x1c5400e4051801a 0x1443a4845b021a) (w 0x7c0c280490ea2 0xc4005800d007a 0x7444c88de803b 0x4cc08a401f807a)) (q (w 0x172c063800f1142 0x1e1402d4031882e 0x140422980310eca 0x21da018c03d01ae) (w 0x1c943ac804984ca 0xc4028c21d125e 0x2c9200fc01d003e 0x1d4097808f0e32))) (q (q (w 0x14041ef818901ae 0xc64a2855f0556 0x7e01e801d003e 0x14dc29883510251) (w 0xf9c4818663030e 0x1d1c39185cb105e 0x14042bf812d021a 0xa62034c03d01ae)) (q (w 0xf4034805101ae 0x3a028c01f003a 0x3e41538285078a 0x4342e58a4b0c86) (w 0x1a601e80d70a02 0xaf4034821d02b1 0x7c00e851900a2 0x2d9c1ac800e803f)))) (q (q (q (w 0x103c5018559017a 0x1d22028c5330ba6 0xcdc09a80350092 0x1c8c05a810d043a) (w 0xd600680510016 0x2c01a80c10815 0x7406b801f00a2 0x76000800d007a)) (q (w 0x1cdc39e809b0079 0x13403e401f803a 0xd600e801f007a 0x1d0c03e8119003d) (w 0x76000801d006a 0x7e207819d00e1 0xd6112814f1595 0xcda024c8e10d15))) (q (q (w 0x874074404d8276 0x136026885680a3 0xf4c20b83c1001d 0xde42c089fa80d3) (w 0x1e62038c001003a 0x692039c68f0d3e 0x62c0b5806b10f2 0x141c2de85a100b2)) (q (w 0x1a41bc800702b6 0x174c2c08b370056 0x340464007801a 0xf4c00e4007800e) (w 0x1644c0876480b3 0x104c007840f07ce 0x13202cc071082a 0x1a02026c38503a6))))))) (q (q (q (q (q (q (w 0x3c02688dd07aa 0x103c02c84150826 0x2092026c01d00e2 0x13426d83790192) (w 0x1c420a8413001e 0xf5c340404d803a 0x16610e821b0eca 0x1a607180750a99)) (q (w 0xfb431880230081 0x134212832d0f12 0x1343a28421153a 0x12c42db40418006) (w 0xfe4020406b896a 0x25c4491824880e3 0x60443f81e880fb 0xcb403e82190496))) (q (q (w 0x2c4c54e88f70846 0x104001804d00e2 0x13408387328083 0x16ea020c1130082) (w 0x3542f240718636 0x2161e8875a80fb 0x19b2043c9f90205 0x1bc0b4408d8322)) (q (w 0x87408f8005011a 0x1be470868c800b 0x19c2046c00d02f9 0x34354408f801a) (w 0xce00680328137 0x2f2051c00d0ff5 0x3400f40a9801a 0x7e20a8076801b)))) (q (q (q (w 0x1e3200cc5030031 0x1de3b1872f063e 0x25d2057c1070f29 0x1bc4978793082e) (w 0x1de3b18077015e 0x1e343b189c70f29 0x1840b08094815f 0x47404d835700f2)) (q (w 0x67435e89bb0cda 0x1d42c082bd003e 0x1e340ea8a2100de 0x1dc3b1877b015e) (w 0xd241528092803f 0x1e606c807c80c3 0x24bc3c9806112e9 0x1dc00f876300de))) (q (q (w 0x1e3423c8086803f 0x22a03ec72f0ef6 0x1743c9821d14d2 0x1f43ca849707a2) (w 0x1bc00f811f03aa 0x1f6411879280bb 0x32a045c06f07a2 0x140458795000e)) (q (w 0x7c02e83d10f26 0x287c022400580de 0x47c15e82690e16 0x13b4037801f000a) (w 0x1e54510877b0f1a 0x2884006400783aa 0x7c00281d5000e 0x22c3ca400780de))))) (q (q (q (q (w 0x7c0028007002e 0xf44037400580de 0x11b2003c07d00ee 0xac42af846302ba) (w 0x2b7c2c1845f0a1a 0x1bc00280070f2a 0x1f5416b400780ee 0x3600380050556)) (q (w 0x343b18a37028d 0x1d401d82d70f2a 0x1400382ab030a 0x24c3ea8794801b) (w 0x1400682ab0062 0x1c5a00bc763000e 0x5c51b867903fe 0x1a4c155800d091e))) (q (q (w 0x3a002c005000e 0x362068007878e 0x29a002c0db0009 0x1ec01a4017897e) (w 0x215c058821d10ee 0x143db8752803f 0x8741b6400581b6 0x5e00b8a8a8063)) (q (w 0x19fa01ac16d0ef9 0x1c201dc68f0a3e 0x91a022caa50202 0x54c108808901fe) (w 0x7d40598023008a 0x1cd2022c1d503e6 0x17600287370082 0x1be3bf804d0e95)))) (q (q (q (w 0x1de3cb804d0ea9 0x1ee3a3804d0ecd 0x1f63a6804d0f11 0x2263da89e90b71) (w 0x22e10c80910489 0x2163be80850d09 0x20b2048c43903d1 0x51c4bc404b8096)) (q (w 0x1343a44095946e 0x1343c8409b8eea 0xf9c40940af8ea2 0x2d641682f3029a) (w 0x2f6391812d0e41 0x25a05fc13d0e99 0x14ec03240c1803a 0x1ac2db813f0b76))) (q (q (w 0x1d9c015874480cb 0x302063c04d0e66 0x30600280c7005e 0x326391804d0e65) (w 0x32e348804d0cfd 0x1d22066c08b00c9 0x1d5a067c7230902 0x3c29980d99046)) (q (w 0x1d406888d9102e 0x28fa06dc2bd00d2 0x13431c802d00c2 0x1d52072c075000a) (w 0x39406883c901b6 0x7406c40db88de 0x1ea073c00501cb 0x39c01680e99046)))))) (q (q (q (q (q (w 0x1406d807508de 0x34401f875481b7 0xdfc4fc8282807f 0xaac01688010296) (w 0x1d423780db007e 0xac0ff899481b7 0x1d443b082ab146e 0x36e237807501b6)) (q (w 0x1402688230f05 0x5600c801481d7 0x28a407588d70bae 0x42c00280db019e) (w 0x21200cc00501b6 0x1cec067c82301f2 0x1bc3a582c10056 0x6600280190eb6))) (q (q (w 0x743a880d9007d 0xae00280110072 0x8740f48135002d 0x2a4501401783aa) (w 0xf1c03f834d0153 0x5c3ab82b70ba6 0x1d4401f80e508de 0x64015800501a2)) (q (w 0x4c1e381e2802f 0x19c1bc808d0172 0x2ec04e85730262 0x2b52033c5830866) (w 0xc403fc0ab0046 0x7544118745043a 0x10dc237800300ce 0x32018c005009a)))) (q (q (q (w 0x3609880c50812 0x140188823015d 0x1400b801901d2 0x3cc023868e8063) (w 0x1d0c0ea80b5056a 0x274033817500ee 0x13ac4af4047800a 0x8c0a6819908ca)) (q (w 0x2bc046c08b105a 0x13421980470f02 0x5d2023c583000a 0x276409a883100b2) (w 0xc402387610eca 0x64237802b002e 0x208c4708084802f 0x1400b801980de))) (q (q (w 0x1d2403a8094802f 0x146423787fd15f6 0xb5a015c00508fa 0x15a018c817068e) (w 0x4c157806d0952 0x34c1508083016e 0x1d441687b5029a 0x19fc009c11f0062)) (q (w 0x1d400e873501f2 0x11bc06887230022 0xac00284830a32 0x29343984057802e) (w 0x2c6407c882300db 0x1c940068721009a 0x1424180390a32 0x3600b802b00ae))))) (q (q (q (q (w 0x4439d80cf00dd 0x11f43b4851904a2 0x360068005002e 0x742998069001d) (w 0x1d401888230eae 0x1d2c06b8005057a 0x14cc1768006802f 0x144118757003a)) (q (w 0x1d442d2874b01ae 0x1e0688751007e 0xae06b80750059 0xb61e483cb00e5) (w 0x3ec08f80331425 0x1cc43b987430d1e 0x139400788e1079a 0x34c14882b1056a))) (q (q (w 0x208c01687b5016a 0x1401580d70b06 0x4e4027882c8057 0x87442b883100a6) (w 0x17d400a402d8006 0xac04d802d00ee 0x4041244015800a 0x284305890b00e2)) (q (w 0x1a2c1eb874101aa 0x20b447087b50046 0x2bc00188230f1e 0x1c00a876f000a) (w 0x6600c8004802b 0x4940384015802a 0x256c06a860b0bd6 0x1741328a3d0142)))) (q (q (q (w 0xa4415583d70e4a 0x2d401187650d02 0x208c41688e10f6a 0x1ec06b875d0006) (w 0x1d64002875b001a 0x1e00380150ec2 0x19fc03a81850025 0x1d5400488e10e46)) (q (w 0x34428c85b31226 0xf243aa40098e92 0x743a480510027 0x34400280090eae) (w 0x26003800d0e96 0x36003806b0089 0x1d1407c83d10195 0xb403b80158792))) (q (q (w 0x3404d8005009a 0x2d2004c0050012 0x1a006c2ab030a 0x2403d875d008a) (w 0x10440544007800a 0x1d5c15b85d3069a 0xfc0c180171046 0x26003874b0ea2)) (q (w 0x60c01c8823008d 0x215a00bc009000e 0x19c3a2821d00fe 0x5c02380af03aa) (w 0x13400c81830072 0x10dc00180050012 0x1d340224009800e 0x14c03140178012)))))))) (q (q (q (q (q (q (w 0x4d405384e702fe 0x87440f83c71062 0x75421b80030b4a 0x5c3ab801d0026) (w 0x146400380050e96 0x1ac04640138012 0x160c0c18005009a 0x2428c80130866)) (q (w 0x1fa200bc019000e 0x8c3da819901aa 0x1f4001882d0166 0x1428c804d0b06) (w 0x5c03781830866 0x10dc00280090026 0xf5c0ba4009800e 0x1d9402286810ec2))) (q (q (w 0xe43ae882311c2 0x1c068875b00f6 0x1edc003c0050012 0x47c47081da8013) (w 0x22009c005072a 0x2200bc4530e7e 0x5c03e801980b6 0x7aa00bc00508a6)) (q (w 0x3c2012c1e9004a 0x16ec1f38a2706f2 0x94108804b0346 0x22c0f9802300d6) (w 0x243da80d313e6 0x16cc0ea838508a6 0x37c012402b802e 0x20ec061402d83aa)))) (q (q (q (w 0x1d14399836f0532 0x1400e841b141e 0x114c004801d01b2 0x25a018c0050056) (w 0x2b2019c10d020e 0x74018821d0306 0x7401980050056 0x1401584530012)) (q (w 0x7400f87448063 0x7e411800503aa 0x1d5c01b82990e3d 0x208c002801d0e8a) (w 0x6200ec01f0a32 0xaf40c2801d017e 0x6601584530062 0xac00c800d0081))) (q (q (w 0x5c00284530012 0x1edc07a809e8013 0x10c01281f4801b 0x1423d81d501ee) (w 0xbc3aa4017843a 0x3241c2800d002e 0x1400487b700de 0x5345938148801b)) (q (w 0x2bc09a80e303e6 0x1d410e80511062 0x4404d847303aa 0x243db806f001a) (w 0xf5c01d4019800a 0x643aa80c113e6 0x1edc00682bd070a 0x661f88a7c801b))))) (q (q (q (q (w 0x132c04883170131 0x2a2c40f879d0fca 0x5c39180110e92 0x16343a6838503aa) (w 0x1edc3a5800d043a 0xf2c3a3401d8012 0x74470803b020e 0x1d12006c7b7001a)) (q (w 0x874016401d81ba 0x34400587b511a2 0xf400e800b941e 0x14004800d0b0a) (w 0x2f400c801a803f 0x7400f810d006a 0x24006803d0b0a 0x2bf40684019800a))) (q (q (w 0x3401e8745039a 0x2c00dc0050012 0x131c537400b800a 0xf44142401d87e2) (w 0x34c04180a51032 0x81400981d50f6a 0x2c0868035003a 0x6c00c800d0012)) (q (w 0x2c00680e68017 0x2c08387568027 0x14004800d007a 0x14f425286108033) (w 0x1d4427687ab12be 0x1d340018019007e 0x754090808b0026 0xf43ab80230e96)))) (q (q (q (w 0x2c39a80050012 0x27c4065400b801a 0x1454497807707ae 0x140058395009a) (w 0xf2400b8076801b 0xe14006807b018e 0x2c02683950efe 0x3608380050012)) (q (w 0x9402c83c90289 0x75447087b50046 0x21ea006c00d070a 0x52401380b1026a) (w 0x35456b80e308a2 0x91c05781b7029a 0x44c41681f50046 0xe5400180551056))) (q (q (w 0x7544d9878900ea 0x24005804d0efe 0x1340838745000a 0x14006800b0082) (w 0x24c05b80a28027 0x47c1af82690542 0x142c2868f0f1e 0x292c2fd40178016)) (q (w 0x1242eb80e3077a 0x218c012401987a2 0x7600b87648037 0xa200fc84f0e6d) (w 0x38c0a481b7030e 0xe9c00c40258ec2 0x7c0f68135004a 0x19404384eb003a)))))) (q (q (q (q (w 0x1ac00682bd00ea 0x754088808b11c2 0x34c1ca8013000e 0x1ed406a882d029a) (w 0x115c2db40198016 0x841c582c70a7a 0x2b5c0f38451004e 0x43c30b401d8006)) (q (w 0x7bc12382450b2a 0x21c00e801f8112 0x1ac3a1873103da 0x754088882d0116) (w 0x3540118395000e 0x1cda010c00b0f6a 0x7a00dc1d50036 0x1ed406a80230116))) (q (q (w 0x7c00e8a4c803f 0x7b4011882d11c2 0x44403587b501aa 0x2c1ca800703aa) (w 0x40400e8246803f 0x7c27687ff019a 0x64010801b03da 0x2384035800d01aa)) (q (w 0x754088882d0f6a 0x8c1ca8013000e 0x13400a40198016 0x64009807700f6) (w 0x56002800b072a 0x1e414a40199046 0x217453c845b1222 0x874001805f03ea)))) (q (q (q (w 0x2c405581d51366 0x5400c874510ae 0xe540068013000e 0xe002800b009a) (w 0x1a5c00b80e10101 0x11dc00487650c7a 0xe540028003000e 0xf140a5400d8016)) (q (w 0x143c3408761026e 0x1c23b846f0012 0x1d40058395000a 0xef404780928027) (w 0x1a2c341835f026e 0x1d4006801307a2 0xc003847708e6 0x41c0058395000a))) (q (q (w 0x41c003847b00da 0x14001800b072a 0x32a003c82311c2 0xa6403b80f3078a) (w 0x754002800b072a 0x1d1409b8061001e 0x11dc0088075015e 0x1c3bf83dd1642)) (w 0xe54004800308de 0x4002800b009a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2506472 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u92 (R u76 Z1440 76) 92),Z2399,Z3489⟩,⟨(R Z323 u5 5),Z1755,Z2661,Z3952⟩,⟨(R u15 Z731 15),(R u110 (R u101 Z1936 101) 110),Z2837,Z4086⟩,⟨(R u21 Z1077 21),(R u121 Z2106 121),(R u121 Z3037 121),Z4154⟩⟩,⟨⟨(R u1 Z38 1),(R u32 Z1515 32),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3635⟩,⟨(R u65 Z446 65),Z1788,Z2690,Z3994⟩,⟨Z818,(R u101 Z1996 101),Z2875,Z4103⟩,⟨(R u21 Z1141 21),(R Z2218 u108 108),(R u121 Z3144 121),(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z2563 u58 58) u178 178),Z3810⟩,⟨(R u76 Z497 76),Z1821,Z2764,(R Z4023 u20 20)⟩,⟨Z924,Z2030,(R u57 Z2926 57),Z4120⟩,⟨(R u32 Z1197 32),(R u110 Z2361 110),Z3260,(R u32 Z1197 32)⟩⟩,⟨⟨Z177,Z1723,Z2626,Z3907⟩,⟨(R u76 Z542 76),(R u37 (R Z1888 u5 5) 37),Z2796,Z4041⟩,⟨(R u92 Z1033 92),Z2055,(R u121 Z2943 121),Z4137⟩,⟨(R u121 Z1271 121),(R u110 Z2379 110),Z3318,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1487 85),Z2409,Z3500⟩,⟨(R (R Z352 u69 69) u79 79),Z1759,Z2676,Z3956⟩,⟨Z777,(R u101 Z1941 101),Z2841,Z4090⟩,⟨(R u21 Z1083 21),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R Z3099 u108 108),Z4160⟩⟩,⟨⟨(R u1 Z45 1),Z1520,(R u110 Z2476 110),Z3649⟩,⟨Z466,Z1798,Z2697,Z4002⟩,⟨(R u21 (R u1 Z842 1) 21),Z2009,(R (R Z2885 u64 64) u184 184),Z4107⟩,⟨(R u85 Z1157 85),Z2222,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),Z2589,Z3820⟩,⟨(R u76 Z501 76),(R (R Z1843 u44 44) u164 164),Z2768,(R Z4027 u20 20)⟩,⟨Z930,Z2043,(R u121 Z2930 121),Z4125⟩,⟨Z1214,(R u110 Z2367 110),Z3291,Z1214⟩⟩,⟨⟨(R u76 Z181 76),Z1728,Z2644,Z3912⟩,⟨(R u92 (R u76 Z599 76) 92),(R u101 Z1894 101),Z2804,Z4045⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2059,(R u121 Z2974 121),Z4141⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2383,Z3325,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1501 32),Z2416,Z3521⟩,⟨Z402,Z1765,Z2680,Z3960⟩,⟨(R u15 Z786 15),(R u37 Z1961 37),Z2852,Z4095⟩,⟨(R u85 Z1106 85),(R u110 Z2161 110),(R u57 Z3112 57),Z4164⟩⟩,⟨⟨(R u65 Z68 65),Z1543,Z2511,Z3665⟩,⟨Z479,Z1808,(R u37 (R u21 Z2716 21) 37),Z4010⟩,⟨(R u85 (R u65 Z873 65) 85),Z2019,Z2907,Z4112⟩,⟨(R u85 Z1168 85),(R u110 (R u101 Z2304 101) 110),Z3206,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u37 (R u1 Z1672 1) 37),Z2593,Z3866⟩,⟨Z510,(R Z1865 u108 108),Z2776,(R Z4031 u20 20)⟩,⟨(R u27 Z956 27),Z2047,(R u121 Z2935 121),Z4129⟩,⟨Z1227,(R u110 Z2371 110),Z3296,Z1227⟩⟩,⟨⟨(R u76 Z185 76),Z1735,Z2648,Z3942⟩,⟨(R Z643 u5 5),(R u101 (R Z1904 u69 69) 101),Z2813,Z4049⟩,⟨(R u85 Z1064 85),(R u57 Z2070 57),(R u121 Z2979 121),Z4145⟩,⟨Z1339,Z2388,Z3352,Z1339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1511 32),(R Z2432 u79 79),Z3546⟩,⟨(R u1 Z415 1),Z1774,Z2685,Z3984⟩,⟨(R u32 Z793 32),(R u101 Z1985 101),Z2859,Z4099⟩,⟨Z1129,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3132 121),Z1129⟩⟩,⟨⟨(R u1 Z90 1),(R Z1549 u96 96),Z2548,Z3689⟩,⟨(R u76 Z488 76),Z1814,(R u101 (R u85 Z2742 85) 101),(R Z4017 u20 20)⟩,⟨Z903,Z2025,Z2911,Z4116⟩,⟨(R u32 Z1190 32),(R u101 Z2316 101),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),(R u32 Z1190 32)⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1698 65) 101),(R (R Z2615 u59 59) u179 179),(R Z3900 u20 20)⟩,⟨(R u27 (R u15 Z529 15) 27),(R Z1870 u108 108),Z2791,Z4037⟩,⟨(R Z983 u91 91),Z2051,(R u121 Z2939 121),Z4133⟩,⟨(R u57 Z1245 57),(R u110 Z2375 110),Z3307,(R u57 Z1245 57)⟩⟩,⟨⟨Z288,Z1751,Z2653,Z3948⟩,⟨Z699,(R u37 Z1911 37),Z2824,Z4082⟩,⟨(R u85 Z1069 85),(R u121 Z2093 121),(R u121 Z3026 121),Z4150⟩,⟨(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R u15 Z2392 15),Z3415,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R u92 (R Z1442 u91 91) 92) u96 96),(R u15 Z2400 15),Z3491⟩,⟨Z333,Z1756,Z2664,Z3953⟩,⟨(R (R (R u15 Z745 15) u31 31) u143 143),(R u101 Z1938 101),Z2838,Z4087⟩,⟨(R u21 Z1078 21),(R u121 Z2109 121),(R u121 Z3039 121),Z4157⟩⟩,⟨⟨(R u1 Z39 1),(R u32 Z1516 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3639⟩,⟨Z455,Z1791,Z2692,Z3996⟩,⟨(R u76 Z821 76),(R u101 Z1997 101),(R (R Z2880 u64 64) u184 184),Z4104⟩,⟨(R u21 Z1142 21),(R Z2219 u108 108),(R u121 Z3150 121),(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1620 32),(R (R Z2565 u58 58) u178 178),Z3813⟩,⟨(R u76 Z498 76),Z1824,Z2765,(R Z4024 u20 20)⟩,⟨Z925,Z2031,(R u57 Z2927 57),Z4122⟩,⟨Z1198,(R u110 Z2362 110),Z3261,Z1198⟩⟩,⟨⟨(R u76 Z178 76),Z1724,Z2641,Z3908⟩,⟨(R u76 Z547 76),(R u101 Z1889 101),Z2797,Z4042⟩,⟨(R u92 Z1035 92),Z2056,(R u121 Z2944 121),Z4138⟩,⟨(R u121 Z1280 121),(R u110 Z2380 110),Z3319,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1493 85),Z2411,Z3505⟩,⟨Z363,Z1760,Z2677,Z3957⟩,⟨(R u32 (R u15 Z780 15) 32),Z1958,Z2842,Z4091⟩,⟨(R u21 Z1085 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3105,Z4161⟩⟩,⟨⟨(R u65 Z63 65),Z1532,(R Z2486 u108 108),Z3651⟩,⟨Z469,Z1799,Z2698,Z4004⟩,⟨(R u21 (R u1 Z849 1) 21),Z2011,Z2888,Z4108⟩,⟨(R u85 Z1159 85),Z2276,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2590,Z3823⟩,⟨Z502,(R (R Z1844 u44 44) u164 164),Z2770,(R Z4028 u20 20)⟩,⟨Z934,Z2044,(R u121 Z2931 121),Z4126⟩,⟨Z1215,(R u110 Z2368 110),Z3292,Z1215⟩⟩,⟨⟨(R u76 Z182 76),Z1729,Z2645,Z3914⟩,⟨(R u92 (R u76 Z603 76) 92),(R u101 Z1895 101),Z2806,Z4046⟩,⟨(R u85 Z1060 85),Z2061,(R u121 Z2976 121),Z4142⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2385,Z3327,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1503 32),Z2420,Z3524⟩,⟨Z404,Z1770,Z2681,(R Z3981 u20 20)⟩,⟨(R u32 (R u15 Z787 15) 32),(R u37 Z1969 37),Z2855,Z4096⟩,⟨(R u85 Z1107 85),(R Z2167 u108 108),(R u57 Z3117 57),Z4165⟩⟩,⟨⟨(R u65 Z71 65),Z1544,(R u121 Z2516 121),Z3666⟩,⟨(R Z480 u12 12),Z1809,(R u37 (R u21 Z2719 21) 37),Z4012⟩,⟨(R u85 (R u65 Z875 65) 85),Z2020,Z2908,Z4113⟩,⟨(R u85 Z1170 85),(R u110 (R u101 Z2307 101) 110),Z3211,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 (R u1 Z1677 1) 37),Z2594,Z3868⟩,⟨Z512,(R Z1866 u108 108),Z2777,(R Z4032 u20 20)⟩,⟨(R Z959 u20 20),Z2048,(R u121 Z2936 121),Z4130⟩,⟨Z1235,(R u110 Z2372 110),Z3298,Z1235⟩⟩,⟨⟨Z186,Z1737,Z2649,(R Z3943 u20 20)⟩,⟨(R (R Z666 u69 69) u79 79),Z1905,Z2814,Z4079⟩,⟨(R u85 Z1065 85),(R u57 Z2074 57),(R u121 Z2980 121),Z4146⟩,⟨(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R u15 Z2389 15),Z3359,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1512 32),Z2435,Z3547⟩,⟨(R u65 Z434 65),Z1775,Z2686,Z3989⟩,⟨(R u32 Z797 32),(R u101 Z1986 101),Z2862,Z4100⟩,⟨(R u21 Z1130 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3137 121),(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1552 u96 96),Z2553,Z3703⟩,⟨(R u76 Z489 76),Z1817,(R u101 (R u85 Z2745 85) 101),(R Z4020 u20 20)⟩,⟨(R Z904 u20 20),Z2026,(R u57 Z2923 57),Z4117⟩,⟨(R u32 Z1191 32),(R u110 Z2356 110),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),(R u32 Z1191 32)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R u101 (R u65 Z1703 65) 101),(R (R Z2616 u59 59) u179 179),Z3901⟩,⟨(R u15 Z530 15),(R u37 Z1874 37),Z2792,Z4038⟩,⟨(R Z988 u91 91),Z2052,(R u121 Z2940 121),Z4134⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u110 Z2376 110),(R Z3313 u96 96),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R Z298 u69 69),Z1752,Z2655,Z3949⟩,⟨(R u110 Z715 110),(R u101 Z1932 101),Z2826,Z4083⟩,⟨(R u85 Z1073 85),(R u121 Z2096 121),(R u121 Z3027 121),Z4151⟩,⟨(R u92 (R u76 Z1434 76) 92),Z2394,Z3420,(R u92 (R u76 Z1434 76) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1470 u31 31) u157 157),(R u15 Z2401 15),Z3495⟩,⟨Z336,Z1757,Z2674,Z3954⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),(R u110 (R u101 Z1939 101) 110),Z2839,Z4088⟩,⟨(R u21 Z1080 21),Z2117,Z3052,Z4158⟩⟩,⟨⟨(R u1 Z43 1),Z1518,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3644⟩,⟨Z459,Z1796,Z2694,Z3998⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1998 101),(R (R Z2881 u64 64) u184 184),Z4105⟩,⟨(R (R Z1154 u31 31) u151 151),(R Z2220 u108 108),Z3158,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3816⟩,⟨(R u76 Z499 76),(R (R Z1839 u44 44) u164 164),Z2766,(R Z4025 u20 20)⟩,⟨Z928,Z2034,(R u57 Z2928 57),Z4123⟩,⟨(R u32 Z1202 32),(R u110 Z2365 110),Z3262,(R u32 Z1202 32)⟩⟩,⟨⟨Z179,Z1726,Z2642,Z3909⟩,⟨(R u92 (R u76 Z594 76) 92),(R u101 Z1890 101),Z2802,Z4043⟩,⟨Z1038,Z2057,(R u121 Z2945 121),Z4139⟩,⟨Z1288,(R u110 Z2381 110),Z3321,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1496,Z2413,Z3517⟩,⟨Z400,Z1761,Z2678,Z3958⟩,⟨(R u15 Z781 15),(R u37 Z1959 37),Z2849,Z4092⟩,⟨(R u85 Z1103 85),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u57 Z3106 57),Z4162⟩⟩,⟨⟨(R u65 Z65 65),Z1533,Z2488,Z3661⟩,⟨Z477,Z1800,Z2699,Z4007⟩,⟨(R u85 (R u65 Z862 65) 85),Z2016,Z2899,Z4110⟩,⟨(R u85 Z1166 85),(R u37 Z2287 37),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1659,Z2591,Z3825⟩,⟨Z504,Z1845,Z2771,(R Z4029 u20 20)⟩,⟨Z936,Z2045,(R u121 Z2932 121),Z4127⟩,⟨Z1220,(R u110 Z2369 110),Z3293,Z1220⟩⟩,⟨⟨Z183,Z1732,Z2646,Z3915⟩,⟨(R (R u76 Z613 76) u108 108),(R u101 Z1896 101),Z2811,Z4047⟩,⟨(R u85 Z1061 85),Z2064,(R u121 Z2977 121),Z4143⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u15 Z2386 15),Z3328,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1504 32),Z2425,Z3525⟩,⟨Z405,Z1771,Z2683,(R Z3982 u20 20)⟩,⟨(R u32 Z791 32),(R u37 Z1970 37),Z2856,Z4097⟩,⟨(R u85 Z1109 85),Z2170,(R u57 Z3118 57),Z4166⟩⟩,⟨⟨Z87,Z1545,Z2537,Z3668⟩,⟨(R Z481 u12 12),Z1811,(R u37 (R u21 Z2720 21) 37),Z4014⟩,⟨Z883,Z2022,Z2909,Z4114⟩,⟨(R u85 Z1171 85),(R u110 (R u101 Z2310 101) 110),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 (R u1 Z1678 1) 37),Z2600,Z3896⟩,⟨(R u27 (R u15 Z524 15) 27),(R Z1868 u108 108),Z2778,(R Z4033 u20 20)⟩,⟨Z969,Z2049,(R u121 Z2937 121),Z4131⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u110 Z2373 110),Z3301,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u76 Z187 76),Z1749,Z2650,Z3944⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1906 37),Z2815,Z4080⟩,⟨(R u85 Z1066 85),(R u57 Z2080 57),(R u121 Z2981 121),Z4147⟩,⟨(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2390,Z3384,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1513 32),Z2444,Z3613⟩,⟨(R u65 Z440 65),Z1785,Z2687,Z3991⟩,⟨(R u76 Z814 76),(R u101 Z1987 101),Z2863,Z4101⟩,⟨(R u21 Z1132 21),Z2216,(R u121 Z3138 121),(R u21 Z1132 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1600 u79 79) u91 91) u96 96),Z2560,Z3756⟩,⟨Z491,Z1818,(R u101 (R u85 Z2746 85) 101),(R Z4021 u20 20)⟩,⟨(R Z906 u20 20),Z2028,(R u57 Z2924 57),Z4118⟩,⟨Z1192,(R u110 Z2358 110),Z3258,Z1192⟩⟩,⟨⟨(R u76 Z175 76),(R u101 (R u65 Z1704 65) 101),(R (R Z2618 u59 59) u179 179),Z3904⟩,⟨(R u27 (R u15 Z531 15) 27),(R u37 Z1875 37),Z2793,Z4039⟩,⟨(R u92 Z1024 92),Z2053,(R u121 Z2941 121),Z4135⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u110 Z2377 110),(R Z3316 u96 96),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z300,Z1753,Z2658,Z3950⟩,⟨Z718,(R u110 (R u101 Z1933 101) 110),Z2829,Z4084⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2100 121),(R u121 Z3028 121),Z4152⟩,⟨(R u92 Z1435 92),(R u15 Z2395 15),Z3447,(R u92 Z1435 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u85 Z1475 85),(R u15 Z2402 15),Z3496⟩,⟨(R (R Z347 u69 69) u79 79),Z1758,Z2675,Z3955⟩,⟨(R (R (R u15 Z749 15) u31 31) u143 143),(R u110 (R u101 Z1940 101) 110),Z2840,Z4089⟩,⟨(R u21 Z1081 21),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u92 Z3096 92),Z4159⟩⟩,⟨⟨(R u1 Z44 1),Z1519,(R u110 Z2475 110),Z3645⟩,⟨Z465,Z1797,Z2695,Z4000⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z2000 101),(R (R Z2884 u64 64) u184 184),Z4106⟩,⟨(R u85 Z1156 85),(R Z2221 u108 108),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),Z2588,Z3817⟩,⟨(R u76 Z500 76),(R (R Z1842 u44 44) u164 164),Z2767,(R Z4026 u20 20)⟩,⟨Z929,Z2042,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4124⟩,⟨(R Z1205 u20 20),(R u110 Z2366 110),Z3263,(R Z1205 u20 20)⟩⟩,⟨⟨Z180,Z1727,Z2643,Z3910⟩,⟨(R u92 (R u76 Z597 76) 92),(R u101 Z1891 101),Z2803,Z4044⟩,⟨(R u21 Z1046 21),Z2058,(R u121 Z2973 121),Z4140⟩,⟨Z1305,Z2382,Z3322,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1500,Z2414,Z3519⟩,⟨Z401,Z1763,Z2679,Z3959⟩,⟨(R u32 (R u15 Z785 15) 32),(R u37 Z1960 37),Z2850,Z4093⟩,⟨(R u85 Z1105 85),(R u110 Z2150 110),(R u57 Z3111 57),Z4163⟩⟩,⟨⟨(R u65 Z66 65),Z1536,(R u57 Z2490 57),Z3663⟩,⟨Z478,Z1801,(R u37 (R u21 Z2710 21) 37),Z4008⟩,⟨(R u85 (R u65 Z868 65) 85),Z2017,Z2906,Z4111⟩,⟨(R u85 Z1167 85),(R u37 Z2291 37),(R u110 Z3204 110),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u37 (R u1 Z1666 1) 37),Z2592,Z3854⟩,⟨Z505,Z1850,Z2774,(R Z4030 u20 20)⟩,⟨(R u27 Z954 27),Z2046,(R u121 Z2933 121),Z4128⟩,⟨Z1221,(R u110 Z2370 110),Z3295,Z1221⟩⟩,⟨⟨(R u76 Z184 76),Z1734,Z2647,Z3916⟩,⟨Z618,(R u101 Z1898 101),Z2812,Z4048⟩,⟨(R u85 Z1062 85),(R u57 Z2067 57),(R u121 Z2978 121),Z4144⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2387,Z3351,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1510,(R Z2430 u79 79),Z3545⟩,⟨(R u1 Z408 1),Z1773,Z2684,Z3983⟩,⟨Z792,(R u37 Z1972 37),Z2858,Z4098⟩,⟨(R u85 Z1112 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3124 57),Z4167⟩⟩,⟨⟨Z88,Z1546,Z2541,Z3670⟩,⟨(R u76 Z486 76),Z1813,(R u101 (R u85 Z2736 85) 101),Z4016⟩,⟨Z901,Z2023,Z2910,Z4115⟩,⟨Z1182,(R u110 (R u101 Z2311 101) 110),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191),Z1182⟩⟩,⟨⟨Z139,(R u101 (R u65 Z1692 65) 101),Z2613,Z3899⟩,⟨(R u27 Z528 27),(R Z1869 u108 108),Z2790,Z4036⟩,⟨Z972,Z2050,(R u121 Z2938 121),Z4132⟩,⟨(R u57 Z1242 57),(R u110 Z2374 110),Z3304,(R u57 Z1242 57)⟩⟩,⟨⟨Z284,Z1750,Z2652,Z3947⟩,⟨Z671,(R u37 Z1908 37),Z2823,Z4081⟩,⟨(R u85 Z1068 85),Z2086,(R u121 Z2982 121),Z4148⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u15 Z2391 15),Z3412,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1514 32),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3632⟩,⟨(R u65 Z443 65),Z1787,Z2689,Z3992⟩,⟨(R u76 Z816 76),(R u101 Z1995 101),Z2869,Z4102⟩,⟨(R u21 Z1133 21),(R Z2217 u108 108),(R u121 Z3143 121),(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z2562 u58 58) u178 178),Z3769⟩,⟨(R u76 Z496 76),Z1819,Z2753,(R Z4022 u20 20)⟩,⟨Z922,Z2029,(R u57 Z2925 57),Z4119⟩,⟨(R u32 Z1196 32),(R u110 Z2359 110),Z3259,(R u32 Z1196 32)⟩⟩,⟨⟨(R u76 Z176 76),Z1712,Z2625,Z3905⟩,⟨(R u27 Z532 27),(R u37 Z1878 37),Z2795,Z4040⟩,⟨(R u92 Z1026 92),Z2054,(R u121 Z2942 121),Z4136⟩,⟨(R u121 Z1268 121),(R u110 Z2378 110),Z3317,(R u121 Z1268 121)⟩⟩,⟨⟨(R u15 Z305 15),Z1754,Z2659,Z3951⟩,⟨(R u15 Z725 15),(R u101 Z1934 101),Z2830,Z4085⟩,⟨Z1076,(R u121 Z2102 121),(R u121 Z3036 121),Z4153⟩,⟨(R u92 (R u76 Z1436 76) 92),(R u15 Z2398 15),Z3488,(R u92 (R u76 Z1436 76) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
