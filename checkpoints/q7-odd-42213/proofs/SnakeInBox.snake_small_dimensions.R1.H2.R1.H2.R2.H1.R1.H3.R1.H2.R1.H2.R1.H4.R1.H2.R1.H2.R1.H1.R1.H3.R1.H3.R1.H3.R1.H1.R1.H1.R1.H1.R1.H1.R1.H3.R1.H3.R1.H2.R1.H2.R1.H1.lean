import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2683657 : Store4 := (node (node (node (node (node (lf 155655) (lf 15906349229) (lf 69825364418639) (lf 3342667)) (node (lf 13892722831) (lf 12819341499) (lf 132506789388457) (lf 85771570872336)) (node (lf 118209782145159) (lf 6912925767) (lf 2039989) (lf 131954281152576)) (node (lf 12953329821) (lf 6510223377) (lf 3277079) (lf 12953329821))) (node (node (lf 9463472261) (lf 8781505959783715618958) (lf 17114587351) (lf 3408225)) (node (lf 1543675923) (lf 69823216672815) (lf 7315497005) (lf 10201423896)) (node (lf 972865490711117960) (lf 1477237857751433224) (lf 69826438225983) (lf 16107864176)) (node (lf 123708011454609) (lf 990910679573102740) (lf 3309861) (lf 123708011454609))) (node (node (lf 11208417415) (lf 132503030833321) (lf 6913040483) (lf 3539303)) (node (lf 117108257235091) (lf 12819292335) (lf 110621361578709332567638062) (lf 12215148598)) (node (lf 103914386186381) (lf 15906480269) (lf 141303956250849) (lf 131956697071716)) (node (lf 10846928735012479320070) (lf 136904298930391) (lf 3473717) (lf 10846928735012479320070))) (node (node (lf 92919001325701) (lf 1387137825643986964) (lf 130857454854342) (lf 3219847)) (node (lf 10256777027746147745798) (lf 565315) (lf 13577312605488242360368) (lf 14228570166)) (node (lf 999903581619568782) (lf 16040714439) (lf 3326211) (lf 999903581619568782)) (node (lf 876591) (lf 122060556427418) (lf 3440961) (lf 876591)))) (node (node (node (lf 1204359) (lf 4228259887) (lf 15101321435) (lf 3359063)) (node (lf 1187857) (lf 106115557073053) (lf 909419) (lf 14228258832)) (node (lf 13745439023113) (lf 127008023109831) (lf 140754200363224) (lf 1736899)) (node (lf 15100813465) (lf 132505178595473) (lf 3424537) (lf 15100813465))) (node (node (lf 13221601413) (lf 35737416605713) (lf 193520556818512) (lf 3514795)) (node (lf 10403111059) (lf 106115691405495) (lf 132507057627309) (lf 11275567132)) (node (lf 1270064576834265106) (lf 1695949) (lf 1720444884026638398) (lf 126458199326806)) (node (lf 1368227) (lf 1540282755446358038) (lf 3326247) (lf 1368227))) (node (node (lf 1122313) (lf 106114751733905) (lf 13134568226422340206660) (lf 3285391)) (node (lf 117108257235077) (lf 1581121) (lf 140203907735759) (lf 16107462768)) (node (lf 8117414157133615939724) (lf 7449747535) (lf 1157564758855909600) (lf 131956831289446)) (node (lf 100616656707719) (lf 123709622493337) (lf 3408183) (lf 100616656707719))) (node (node (lf 42333143965709) (lf 1396149973036711974) (lf 130857387475110) (lf 3441021)) (node (lf 10268893319) (lf 1614019) (lf 8892402629997261095088) (lf 126456051843126)) (node (lf 35736342732825) (lf 16040714383) (lf 3514795) (lf 35736342732825)) (node (lf 1532079) (lf 123709890928845) (lf 3547567) (lf 1532079)))) (node (node (node (lf 1597587) (lf 4228243471) (lf 140202833862863) (lf 3490135)) (node (lf 82209907429036952849055752) (lf 864795044384964764) (lf 1941613) (lf 85772107743256)) (node (lf 1261021641035644936) (lf 1035941177349128326) (lf 8523833435) (lf 2031811)) (node (lf 88521223381137) (lf 132506252353681) (lf 3195163) (lf 88521223381137))) (node (node (lf 2617319431) (lf 11216124826914795126800) (lf 123710025179297) (lf 3424613)) (node (lf 29138736029715) (lf 12953575607) (lf 69826572574823) (lf 117658213859356)) (node (lf 12550627475) (lf 1053962173398220994) (lf 1153061708313116862) (lf 139652339056726)) (node (lf 55528894275589) (lf 122060287959238) (lf 3260715) (lf 55528894275589))) (node (node (lf 1677795333) (lf 3691421747) (lf 61029808365607) (lf 3457393)) (node (lf 30238247673875) (lf 175926223028256) (lf 131407143362735) (lf 1736872)) (node (lf 10403111055) (lf 7449862223) (lf 1157561459784024256) (lf 2031723)) (node (lf 127005875364007) (lf 1008925627905638552) (lf 3522871) (lf 127005875364007))) (node (node (lf 95118293082253) (lf 104465886920854) (lf 7584161895) (lf 3359103)) (node (lf 118207768879239) (lf 6778560517) (lf 1007699) (lf 139650191573046)) (node (lf 53330676293661) (lf 7583965263) (lf 3211535) (lf 53330676293661)) (node (lf 3288702989) (lf 995415378645057692) (lf 3408201) (lf 3288702989)))) (node (node (node (lf 2483101701) (lf 16040452263) (lf 14967070935) (lf 3244383)) (node (lf 7674638256168252850316) (lf 35738356211759) (lf 7584194637) (lf 117657945423896)) (node (lf 7969714099905612644488) (lf 1477237857751449668) (lf 3113082) (lf 15302557796)) (node (lf 123705863938193) (lf 5839151123) (lf 3490077) (lf 123705863938193))) (node (node (lf 4765048839) (lf 132504104607919) (lf 9445746397716005191840) (lf 3408231)) (node (lf 29138736029701) (lf 17114341567) (lf 69826572574767) (lf 10469859356)) (node (lf 1286173) (lf 14027432133) (lf 141304358969537) (lf 131956428636256)) (node (lf 8412526040113556504708) (lf 122060220711062) (lf 3326257) (lf 8412526040113556504708))) (node (node (lf 92918464454791) (lf 3691405331) (lf 13208364209916567142438) (lf 3391859)) (node (lf 47832447000599) (lf 1153027620231151776) (lf 62129856946225) (lf 2031784)) (node (lf 14966513807) (lf 14966989007) (lf 3227907) (lf 139654083887216)) (node (lf 8560081976655523119240) (lf 6376087635) (lf 3277119) (lf 8560081976655523119240))) (node (node (lf 9731956871) (lf 104465886920854) (lf 128108608659625) (lf 3473791)) (node (lf 118209782145171) (lf 1026932878448541828) (lf 679987) (lf 125357211287616)) (node (lf 53330676293649) (lf 5436448785) (lf 3227925) (lf 53330676293649)) (node (lf 15906250925) (lf 53332690001999) (lf 3195211) (lf 15906250925))))) (node (node (node (node (lf 9518817198302440767492) (lf 15906218125) (lf 12913288357932669026382) (lf 3391821)) (node (lf 11745222791) (lf 12685107355) (lf 136905372803241) (lf 11275468816)) (node (lf 7896026202252887867526) (lf 5839052807) (lf 1876181) (lf 16644571200)) (node (lf 15100813469) (lf 7583965201) (lf 3326231) (lf 15100813469))) (node (node (lf 10000343173) (lf 1450033) (lf 17114587343) (lf 3440993)) (node (lf 1812127763) (lf 11732417495893935570990) (lf 110016382146554406048989228) (lf 131951596797976)) (node (lf 1269787) (lf 647245) (lf 1720444884832075870) (lf 2031828)) (node (lf 303139) (lf 1761367) (lf 3211559) (lf 303139))) (node (node (lf 13355901063) (lf 106114751766673) (lf 1876069) (lf 3309933)) (node (lf 117108525670547) (lf 140200551833775) (lf 110621361574202983892762670) (lf 12886237248)) (node (lf 121508719730843) (lf 8707854109071898083468) (lf 141303956250817) (lf 16644866148)) (node (lf 10847144907794593103878) (lf 123709622509721) (lf 3506485) (lf 10847144907794593103878))) (node (node (lf 92919001391241) (lf 169328347742228) (lf 130857454854310) (lf 3375485)) (node (lf 10256777044238822162438) (lf 581699) (lf 13577312604388730732592) (lf 117659958689846)) (node (lf 999903581619536014) (lf 13893165199) (lf 3350935) (lf 999903581619536014)) (node (lf 10994736881380318609442) (lf 123709890978005) (lf 3473729) (lf 10994736881380318609442)))) (node (node (node (lf 1335431) (lf 7449485359) (lf 123710025162959) (lf 3408215)) (node (lf 44532435656713) (lf 864795044787683500) (lf 1007723) (lf 123154966773776)) (node (lf 18143619751945) (lf 127007486173319) (lf 1040507) (lf 16107044931)) (node (lf 12953329809) (lf 132506252353741) (lf 3473689) (lf 12953329809))) (node (node (lf 7231862348606289805445) (lf 62126769446957) (lf 193520556818464) (lf 3539297)) (node (lf 84672462880915) (lf 12953575611) (lf 1080994218402152620) (lf 100066027552796)) (node (lf 10537361555) (lf 1679555) (lf 140754603065566) (lf 14362173526)) (node (lf 1351717) (lf 1540278906820018198) (lf 3162411) (lf 1351717))) (node (node (lf 13745036271623) (lf 132504104607913) (lf 13134568226422340206628) (lf 3342703)) (node (lf 117108525670533) (lf 35738356162593) (lf 140203907735727) (lf 2031651)) (node (lf 8117414157133615890572) (lf 6375989319) (lf 1157564758855909568) (lf 16644882534)) (node (lf 127005875314855) (lf 136903762026649) (lf 3424567) (lf 127005875314855))) (node (node (lf 86321394720901) (lf 1396149973036711958) (lf 1908841) (lf 3473789)) (node (lf 12282175639) (lf 1630403) (lf 9445818464106941382832) (lf 12214689846)) (node (lf 53328528777241) (lf 8781650092566125265038) (lf 3547567) (lf 53328528777241)) (node (lf 1053944579064430754) (lf 123709890928797) (lf 3227973) (lf 1053944579064430754)))) (node (node (node (lf 873787397950718084) (lf 7449600047) (lf 15101321423) (lf 3539287)) (node (lf 97316511015053) (lf 1564735) (lf 7584194661) (lf 100065759117336)) (node (lf 1261025489527685128) (lf 5436399685) (lf 8523833403) (lf 17046683715)) (node (lf 106113677893785) (lf 1080987069898670284) (lf 3244315) (lf 106113677893785))) (node (node (lf 4764803079) (lf 106114751783081) (lf 141302345474257) (lf 3457381)) (node (lf 29139004465171) (lf 140200686117047) (lf 62129856897103) (lf 123155772080156)) (node (lf 14698111123) (lf 1679437) (lf 140203706269886) (lf 125359358771296)) (node (lf 10773348923200854310916) (lf 999917878962077846) (lf 3309867) (lf 10773348923200854310916))) (node (node (lf 1677860873) (lf 3959857203) (lf 13208364209916567371846) (lf 3482023)) (node (lf 47830433718291) (lf 1441187619047604256) (lf 8855513644349823500462) (lf 15033761888)) (node (lf 12819062935) (lf 7449731087) (lf 3162371) (lf 2031851)) (node (lf 8486285992611741450374) (lf 1117012018962530456) (lf 3359035) (lf 8486285992611741450374))) (node (node (lf 112710479126669) (lf 12752183462) (lf 7584161893) (lf 3383707)) (node (lf 118209782161559) (lf 11953940561512599404548) (lf 1007667) (lf 13087801408)) (node (lf 35736342700049) (lf 62128917192783) (lf 3457297) (lf 35736342700049)) (node (lf 7315267629) (lf 1826911) (lf 3424585) (lf 7315267629)))) (node (node (node (lf 4630585349) (lf 12819226767) (lf 17114587355) (lf 3293535)) (node (lf 7674638256168252850312) (lf 69823350956087) (lf 7584194605) (lf 123155503644696)) (node (lf 972865490711134356) (lf 1477224662940811272) (lf 25502367852) (lf 15436775526)) (node (lf 123708011454621) (lf 14832836821) (lf 3277089) (lf 123708011454621))) (node (node (lf 11208302727) (lf 132503030849681) (lf 9445746397716005126304) (lf 3424615)) (node (lf 29139004465157) (lf 12819325111) (lf 69826438291535) (lf 131951865233436)) (node (lf 1279039888305635348) (lf 14832771277) (lf 141304358904033) (lf 16644833376)) (node (lf 1368103) (lf 123709622509781) (lf 3375413) (lf 1368103))) (node (node (lf 92919001325703) (lf 1482805) (lf 13208364209366475784230) (lf 3252619)) (node (lf 47832446984211) (lf 9445602264933595480224) (lf 13577312605488510992464) (lf 14228553780)) (node (lf 855771900466610318) (lf 16040730831) (lf 3252619) (lf 17047683198)) (node (lf 1044931881915957384) (lf 8255135771) (lf 3350935) (lf 1044931881915957384))) (node (node (lf 96216999387271) (lf 4228341787) (lf 136905372803303) (lf 3506559)) (node (lf 12282159239) (lf 1630279) (lf 1666398938913718322) (lf 126456722931776)) (node (lf 10625756967207516209168) (lf 62128917192781) (lf 3293461) (lf 10625756967207516209168)) (node (lf 12684992677) (lf 69825498701911) (lf 3244363) (lf 12684992677))))) (node (node (node (node (lf 1106053) (lf 8707709976289488437388) (lf 123710025195735) (lf 3490125)) (node (lf 13892968591) (lf 104466222637210) (lf 1117024664621449384) (lf 100065222246416)) (node (lf 1253401) (lf 56630687948871) (lf 1745077) (lf 139650862661696)) (node (lf 10805780625) (lf 132506252353743) (lf 3375385) (lf 10805780625))) (node (node (lf 11074084997) (lf 35737416622097) (lf 9371954918371161194702) (lf 3473761)) (node (lf 82814444134824463330082835) (lf 11732696719620923932718) (lf 132507057823949) (lf 16644243480)) (node (lf 1270046982634954770) (lf 745549) (lf 1720444884832075838) (lf 17047388286)) (node (lf 319523) (lf 52232641372183) (lf 3227943) (lf 319523))) (node (node (lf 13356032135) (lf 132504104607917) (lf 59930430971973) (lf 3211631)) (node (lf 86321931657349) (lf 17114325175) (lf 140203907735783) (lf 1736739)) (node (lf 8117288054694580748428) (lf 1695823) (lf 141303956119745) (lf 139653278580836)) (node (lf 100617059377319) (lf 136903762043033) (lf 3522869) (lf 100617059377319))) (node (node (lf 1155085) (lf 1499191) (lf 1071984270166769830) (lf 3391869)) (node (lf 10268893331) (lf 680003) (lf 9445818464107210014928) (lf 123157516910646)) (node (lf 1318945) (lf 16040845519) (lf 3416479) (lf 1318945)) (node (lf 1433773) (lf 123709890977949) (lf 3506497) (lf 1433773)))) (node (node (node (lf 1597575) (lf 4228243495) (lf 140202833862871) (lf 3424599)) (node (lf 44533509398537) (lf 864795044787683484) (lf 1941739) (lf 131951059927056)) (node (lf 10330320810210796666888) (lf 127008023044231) (lf 1007707) (lf 16107724912)) (node (lf 15100813457) (lf 123709085556881) (lf 3490073) (lf 15100813457))) (node (node (lf 1105927) (lf 62126769446929) (lf 1585320401457250336) (lf 3375461)) (node (lf 1220629) (lf 140200686117051) (lf 1067481769849749676) (lf 105563585773596)) (node (lf 12550643867) (lf 1794255) (lf 140754603065534) (lf 131955757547606)) (node (lf 29140078338053) (lf 1540282755446259734) (lf 3195179) (lf 29140078338053))) (node (node (lf 1140924423) (lf 132503030800529) (lf 13134550210374361710628) (lf 3375473)) (node (lf 7822230220957683957892) (lf 1441187619047604256) (lf 140203773452495) (lf 2031779)) (node (lf 12819112087) (lf 7449731143) (lf 1157564758855778496) (lf 139653412798566)) (node (lf 127004935774343) (lf 136904298930329) (lf 3473719) (lf 127004935774343))) (node (node (lf 95117487743109) (lf 1396146124410372118) (lf 62129454243941) (lf 3506557)) (node (lf 14429659287) (lf 1613893) (lf 9445818463007429755056) (lf 131953610063926)) (node (lf 35736342732817) (lf 1712209) (lf 3383707) (lf 35736342732817)) (node (lf 1417261) (lf 123709890863261) (lf 3342661) (lf 1417261)))) (node (node (node (lf 1089541) (lf 16040468655) (lf 17114603743) (lf 3359067)) (node (lf 6493974569610265067656) (lf 35738356244535) (lf 62129722662989) (lf 105563317338136)) (node (lf 1261025489527668744) (lf 7047012361) (lf 25502367852) (lf 14363033686)) (node (lf 123705863938201) (lf 1080978823360118928) (lf 3277083) (lf 123705863938201))) (node (node (lf 2617434119) (lf 97318524493969) (lf 9445746397716005191888) (lf 3539301)) (node (lf 15944596496389) (lf 12953575599) (lf 62129856897071) (lf 125354795368476)) (node (lf 14698373275) (lf 7315529805) (lf 141304358969585) (lf 126458870415456)) (node (lf 95119098552453) (lf 122060287959190) (lf 3326251) (lf 95119098552453))) (node (node (lf 9739988966106397196292) (lf 3557187603) (lf 13208364209916567371814) (lf 3539313)) (node (lf 30238247673863) (lf 175926222913568) (lf 9372026984762365821102) (lf 1376363)) (node (lf 14966546575) (lf 100949364644900102929432590) (lf 3187075) (lf 17046683755)) (node (lf 8486322024707295297670) (lf 1117015867454570648) (lf 3391803) (lf 8486322024707295297670))) (node (node (lf 112711552868493) (lf 12752183446) (lf 132506789404901) (lf 3408255)) (node (lf 12282159251) (lf 125908377247941) (lf 811091) (lf 14228652096)) (node (lf 53328528744465) (lf 6510223437) (lf 3490067) (lf 53328528744465)) (node (lf 7315234853) (lf 53332690034775) (lf 3457353) (lf 7315234853)))) (node (node (node (lf 2483200005) (lf 16040583343) (lf 140202699579599) (lf 3318163)) (node (lf 7674638256168252833928) (lf 69823350956079) (lf 7315693645) (lf 125354526933016)) (node (lf 972861642219094152) (lf 1477237857080344584) (lf 3113068) (lf 1736811)) (node (lf 123705863905425) (lf 119311307415701) (lf 3178789) (lf 123705863905425))) (node (node (lf 13355786375) (lf 106114751766697) (lf 9445746397715736690848) (lf 3457383)) (node (lf 10182728842672787832836) (lf 140200551866551) (lf 69826438291503) (lf 16644276252)) (node (lf 1279039888305635340) (lf 15906513101) (lf 141304358904001) (lf 139653010145376)) (node (lf 56628540203047) (lf 136903762043093) (lf 3391797) (lf 56628540203047))) (node (node (lf 84122371432581) (lf 169328347856932) (lf 128108608413863) (lf 3449251)) (node (lf 47832446984199) (lf 1153027620231053472) (lf 13577312605488510992432) (lf 16644472884)) (node (lf 999887088542466190) (lf 14027448463) (lf 3260675) (lf 999887088542466190)) (node (lf 1044931881915941000) (lf 12765696389844703002650) (lf 3375425) (lf 1044931881915941000))) (node (node (lf 113809185431687) (lf 8254873627) (lf 132506789404841) (lf 3539327)) (node (lf 14429642887) (lf 5839118407) (lf 2040037) (lf 12885778496)) (node (lf 10805813401) (lf 53331750395921) (lf 3326229) (lf 10805813401)) (node (lf 11611185293) (lf 69825498701903) (lf 3260747) (lf 11611185293))))) (node (node (node (node (lf 1597573) (lf 3288719399) (lf 140202833862875) (lf 3359055)) (node (lf 927837190414786694) (lf 106115557187741) (lf 893035) (lf 105562780467216)) (node (lf 18143619768341) (lf 56630687883271) (lf 17249018073) (lf 1736771)) (node (lf 12953329817) (lf 123709085573265) (lf 3408153) (lf 12953329817))) (node (node (lf 10000375941) (lf 62126769446959) (lf 1843297) (lf 3490145)) (node (lf 10134659219) (lf 11732696719070832541742) (lf 132507057823917) (lf 139648178307096)) (node (lf 1270064574820999186) (lf 12175328519692063703106) (lf 1720444884831944766) (lf 125358687682646)) (node (lf 1351843) (lf 1540282755446358086) (lf 3309863) (lf 1351843))) (node (node (lf 7305658333200028598407) (lf 132503030833297) (lf 59930430971941) (lf 3244399)) (node (lf 117108525703317) (lf 17114325167) (lf 132507192058063) (lf 1736867)) (node (lf 8117414157133615939732) (lf 6376005711) (lf 141303419248833) (lf 15435915366)) (node (lf 127005338443943) (lf 136904298930389) (lf 3359031) (lf 127005338443943))) (node (node (lf 24740957921293) (lf 34638307581975) (lf 127558852591782) (lf 3416479)) (node (lf 118207768879251) (lf 811075) (lf 9445818464107210014896) (lf 125356540198966)) (node (lf 18143888220177) (lf 14966972559) (lf 3449251) (lf 18143888220177)) (node (lf 1532077) (lf 121510733455517) (lf 3522881) (lf 1532077)))) (node (node (node (lf 1335443) (lf 7449468967) (lf 15101321431) (lf 3473751)) (node (lf 82208726765350394861289480) (lf 851282596235411612) (lf 1958123) (lf 16644177936)) (node (lf 1261025489527685140) (lf 963883583311200390) (lf 1007675) (lf 2031683)) (node (lf 15101075617) (lf 132505178579089) (lf 3522841) (lf 15101075617))) (node (node (lf 1543577607) (lf 11215908654132681342992) (lf 193520556703776) (lf 3391845)) (node (lf 15944596496403) (lf 106115691372719) (lf 1957999) (lf 14228357148)) (node (lf 14698127515) (lf 1925327) (lf 140754602934462) (lf 16644751446)) (node (lf 55528894341157) (lf 12617996332616565440534) (lf 3244331) (lf 55528894341157))) (node (node (lf 1677795335) (lf 132504104607889) (lf 1892455) (lf 3408241)) (node (lf 1237015) (lf 175926223028272) (lf 140203773452463) (lf 12886278208)) (node (lf 14966841505) (lf 5302181903) (lf 1157564758318907584) (lf 16107044971)) (node (lf 100617059360903) (lf 1117015867454570708) (lf 3506487) (lf 100617059360903))) (node (node (lf 112709673787525) (lf 11437260579116744491030) (lf 7047274597) (lf 3539325)) (node (lf 100615582834823) (lf 6778626117) (lf 1007715) (lf 16644489270)) (node (lf 53328528777233) (lf 6510223439) (lf 3211529) (lf 53328528777233)) (node (lf 3288703013) (lf 121510330736797) (lf 3375433) (lf 3288703013)))) (node (node (node (lf 872488965) (lf 12819226791) (lf 140202699612375) (lf 3211615)) (node (lf 7674566190327676371080) (lf 69823350956091) (lf 62129722662957) (lf 14228324376)) (node (lf 720660063086346376) (lf 5436383241) (lf 25502367852) (lf 15034122336)) (node (lf 106113677893777) (lf 6107619411) (lf 3391773) (lf 106113677893777))) (node (node (lf 4764917767) (lf 106114751783057) (lf 8302034753247350751392) (lf 3359079)) (node (lf 29139004497941) (lf 140200686117039) (lf 69826572574799) (lf 126454307012636)) (node (lf 981886983818403986) (lf 12249124497688531337228) (lf 141304358969569) (lf 15033262176)) (node (lf 125905692598437) (lf 118761685827734) (lf 3211569) (lf 125905692598437))) (node (node (lf 84122371432583) (lf 3959873587) (lf 13208337187768711561254) (lf 3359091)) (node (lf 47830433718279) (lf 869299194305052832) (lf 1974385) (lf 16107503728)) (node (lf 12819030159) (lf 14027448519) (lf 3195139) (lf 16644964464)) (node (lf 1044931881915957412) (lf 1794139) (lf 3211583) (lf 1044931881915957412))) (node (node (lf 1216014783430647814) (lf 12282282134) (lf 136904835916005) (lf 3441023)) (node (lf 14429642899) (lf 117111747289221) (lf 811059) (lf 123158187999296)) (node (lf 53330676293657) (lf 7583965261) (lf 3178773) (lf 53330676293657)) (node (lf 12685025453) (lf 69825498701915) (lf 3539273) (lf 12685025453)))) (node (node (node (lf 4630814725) (lf 16040452239) (lf 14967038159) (lf 3375457)) (node (lf 1204243) (lf 69823216705591) (lf 7315693613) (lf 126454038577176)) (node (lf 972865490711134344) (lf 1477237857751449608) (lf 2089087) (lf 1925332)) (node (lf 123708011454617) (lf 14564368533) (lf 3227941) (lf 123708011454617))) (node (node (lf 11208351879) (lf 97318390276241) (lf 9445746396616225063072) (lf 3506535)) (node (lf 86321931657363) (lf 17114325179) (lf 110620845065368920025317422) (lf 139648446742556)) (node (lf 1279039888305586188) (lf 13758931085) (lf 141304358772929) (lf 126459138850916)) (node (lf 56628540137479) (lf 119311441764505) (lf 3424565) (lf 56628540137479))) (node (node (lf 92918464454789) (lf 169328347856916) (lf 131407143297191) (lf 3187075)) (node (lf 10256632912558071889926) (lf 1153027620096835744) (lf 13577312605488510795824) (lf 105565330604086)) (node (lf 999903581619568790) (lf 14966972615) (lf 3293443) (lf 999903581619568790)) (node (lf 876589) (lf 14967070875) (lf 3408193) (lf 876589))) (node (node (lf 11745239183) (lf 11585104751532957909018) (lf 136904835915945) (lf 83572547584016)) (node (lf 14429905047) (lf 6912860231) (lf 2040021) (lf 15772155968)) (node (lf 10805813393) (lf 7584096337) (lf 3211543) (lf 10805813393)) (node (lf 12684992653) (lf 69825364451415) (lf 3293515) (lf 12684992653))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x188a3aec301074d 0x149a3afc5890cba 0xadc0f547618a16 0x13c429342ad855a) (w 0x18be333862e8ec7 0x18241d647658c9e 0x44c3b3c5850ada 0x107620e83b08ed3)) (q (w 0x171a3b5c6730c11 0x1dbe2c2876d8ce6 0x1dc6128810f04d6 0x18843b9c6670cc9) (w 0x10ac3bbc5150eeb 0x15542ce81b28ef3 0x21a3bdc0030aa6 0x12c42924087843e))) (q (q (w 0xea43b585848efb 0x1e06279826a8eff 0x15a433b85cf0a4e 0x1e0e30686110ace) (w 0x9aa3c2c4f90751 0x3b41da478784a2 0x1e2e33986708f13 0x3a4009478d8cc6)) (q (w 0x1dcc327478f81ca 0x1e4e26d85150f23 0x13e43cac0b704bd 0xaac15a81ea8f2f) (w 0x1e6e0c3811e8f33 0x165a3cec44108a5 0x1e86310879f8cce 0x1e8e39d818f0e05)))) (q (q (q (w 0x195e2b6865709f5 0x165c3d2c6670bbd 0x1e9e33085f88b2f 0x19c43d4c6730c3d) (w 0x16fa3d6c42d0f57 0x1e6c37b47af8cba 0x14ba3d8c11f0312 0x194c30747b38572)) (q (w 0x1db42dd47b58c7a 0xae415886f08f6f 0x1eee16282708f73 0x18223dec2c504e9) (w 0x187c21747a98f52 0x1f063d483a68f7f 0x17943e1c6290c4d 0x1f1e3d285bc8f8b))) (q (q (w 0x4a61ed827d0251 0x9f638287bd0dbd 0xed21edc50b0a45 0x13c429147c9881e) (w 0x149a3e6c3a70f97 0x1f4628587cf8536 0x16423e9c6730bb9 0x19cc33145918cc2)) (q (w 0x37e2bf80de8fab 0x7aa2bfc76d0bb9 0x5f40ae47d7847a 0x1f6e339864c8fb3) (w 0x15a42cc47dd8c6e 0x1f7e3b284e28b33 0xc9c2d9861d0bfd 0xd4c3e647e183c6))))) (q (q (q (q (w 0xa4c13a434f869e 0x61c15c82dc86a7 0x78c2b185b48f9b 0x1f8e3b183a68b6b) (w 0x1e223f2c2b902c5 0x12c429447898842 0x160e2b185828fcf 0x4a3f4c6670b79)) (q (w 0x170a388c6cd0e22 0x4ac05547eb8c52 0x7aa3f7c0c30fdb 0x1f4c33842bd857a) (w 0x1fc615882748fa7 0x1fce38b819f0de9 0x18da3fac1950231 0x16cc0f147f78ce6))) (q (q (w 0x62420a843c8b67 0x19c63ed86708ff3 0x1f6e0c784150fc9 0x1b023f2c7630751) (w 0xb42360c1a904ee 0x171c13647fb8afe 0x1ebc33447fd8ada 0x2dc28c825f0f5f)) (q (w 0x200632e86688fff 0x145a401c7af0a31 0x1db433148058f1a 0x142c14d851904d2) (w 0x20262ee82d0900f 0x202e06280bf0025 0x203637a85390e49 0x203e14d87fb04d1)))) (q (q (q (w 0xb443d2c7a50cc9 0x1a2411682d49023 0x14643d7825c9027 0x205e0e586d0902b) (w 0x56c1af83df0849 0x15ac33743df82c6 0x20660b8880e884b 0x12fc19387a70c89)) (q (w 0x19dc30887e28f4f 0x172c2e785670ad2 0x1f8e14d83fb04d2 0x19dc306c65d0c19) (w 0x13e43e7881b874e 0x1f3e1fd87e309e6 0x188c3f1c65d0be5 0x207e216881d863e))) (q (q (w 0x10962e884250a2d 0x172e33b865d0b95 0x14623bbc7770851 0x1462410c5650cca) (w 0x209621788238eea 0x9a2413c25104b9 0x158c2b0482984a2 0x158e27f86968ac3)) (q (w 0x20ae33d87c30851 0x1842416c76b0cc5 0x20be2e786118c52 0x1462418c29b1051) (w 0x20d633188338a16 0xb6241bc775085d 0x1f1416848398552 0x1f04215483b8856)))))) (q (q (q (q (q (w 0x20f6175830e8f83 0x20fe022842106be 0xb42420c8110a31 0x211612f88438f8e) (w 0x5dc423c37f085d 0x117c41f852a9093 0x208e411842a907f 0x212e27581f909c9)) (q (w 0x12b240bc8170dc1 0xc3a272c4e51096 0x13fc1e8484b86be 0x1e9428b484d8a12) (w 0x203a428c2d5109f 0x9b2429c25102ee 0x9441d68855905e 0x21661fd885781b2))) (q (q (w 0x145a42dc49b0a2d 0x15ac2c7485d89b2 0x1b84128880e8b1f 0x6ec0bb86d10396) (w 0xb741448798901f 0xb6242fc18105be 0x8f40f58799050e 0x1ffc357818110be)) (q (w 0x72c0e386e104a2 0x1b44285871f0352 0x140436d880f0dea 0x158c27f872509fe) (w 0x1564001480f907e 0xcf425645598ab6 0x57a2adc4e709d6 0x16d43254861825a)))) (q (q (q (w 0x17462b585d090c7 0x1712432c12d0291 0x16bc0f145c58ad6 0x219e27784488b5f) (w 0x14722fdc5fb064d 0x194c32848698f4a 0x14ca435c6250ca3 0x21be149886d87e6)) (q (w 0x106c438c12f07c1 0x16f4333858690e7 0x21de31785f090eb 0x179c271856b0ca9) (w 0x17d632985f48ad7 0x55404a48798b16 0x21ee029868282ab 0x21f608a875f085d))) (q (q (w 0x21fe0bb816b0d59 0x154e2aa85530005 0x10aa2aac12b02bd 0x21541d5488182d6) (w 0x221606c82511107 0x211a443c2b30a59 0x21b421548898c42 0xb542f285690c4e)) (q (w 0x21b60c582d68ad3 0x17842c4c65d0b11 0x218a446c10f1117 0x149c10984bf052e) (w 0x14408a48638a46 0xeac27c826c911f 0x224e27c83aa9123 0x171e2e386091121))))) (q (q (q (q (w 0x1826285829b1081 0x124c448c4fd0e31 0x14d433187210a2e 0x13c42e387250ada) (w 0x15b644280d910b2 0x45242cc2c50a65 0x15b440b48858172 0x1b6c2b181bb05f6)) (q (w 0x1c922b6c80f0a02 0x150c29a86f510a6 0x10b443782d090a7 0x20cc392880d02ee) (w 0x159c33285e10c46 0x159e2f885f30aca 0xa4c2f9c7fb1051 0x20340bb84210a66))) (q (q (w 0x2052311c7150e4a 0x153c12481dd0356 0x1a24311851f0a16 0x159c18f804900a6) (w 0xdfc27e871908e6 0x1b8412888530e42 0x203c2b686d10396 0x6ec21382fb0db6)) (q (w 0x14042b1845f08ba 0xa4c06783de8acf 0x51a1efc26904da 0xd8c187456d8256) (w 0x203e03880988c47 0x205612f84f30a31 0x15962b285bd0cca 0x43c2c687eb04bd)))) (q (q (q (w 0xeb43d4842c8b7b 0x214e43c81128fd7 0x14ca123c2470131 0x13fc2b3486f857e) (w 0x19b42e188148acf 0x25e02e8096902b 0x206244ac12f028d 0x5f408d481984a2)) (q (w 0xf7a405c80b112f 0x199433385c90c46 0x61c02282eb0376 0x6ec3e786f50a32) (w 0x142c128842705f6 0x159c27f87150e4a 0x11cc1bf831e87bf 0x199c39080490be2))) (q (q (w 0x1bd433285430f36 0x202c35788190a32 0x1c9438c850b01da 0xbac17d81a90376) (w 0x141c27f84fd008a 0x13fc370856707be 0x199627f86d087bf 0x14523e7c84304b9)) (q (w 0x72c332480b8926 0xdd421443df87be 0xe04313842e9033 0x1ea421448438c52) (w 0x25e03580968f53 0x572141c2830515 0x25c009878f0256 0xbac1af835706c6))))))) (q (q (q (q (q (q (w 0x18a42f282d4812f 0xeaa1b1c42f0c4e 0x1bd2137c26f105e 0xf7c29c862789fe) (w 0x11417586228f1f 0x1abc04b86888c47 0x22660b2817102f2 0x614344822d0ad1)) (q (w 0x25c2ee88128ad3 0x3942e381370ce6 0x15a40b18161019e 0xcb444c85f30526) (w 0x6ec27f8721061e 0x11417582fb0352 0x159c22f862310de 0x25e3c783df0a6a))) (q (q (w 0x25e04b84ff102d 0x25c09bc4ff0e29 0x25e02282eb1096 0xf7c04b83c50f11) (w 0x5c441140978ace 0x15a627f86da87bf 0x25e04b85c78a02 0x79e14681e70521)) (q (w 0xa36285816f1045 0xdfc249850b0eed 0x1c94390829187f6 0x14ac27287150e32) (w 0xcbc194835f06ae 0x142427e83c5061e 0x117402282eb09fe 0x25e04b856708be)))) (q (q (q (w 0x97a187c3cd0a11 0xf1c392432f8f6e 0x25c41f873d0a12 0x13fc392445d88ba) (w 0x1974334851c89cb 0xd5c21b45678b7e 0x188e44682d48b7f 0x1c5a3c7c16905a9)) (q (w 0x139429b87b789fe 0x9d222ec09708ba 0xcf4273481381d6 0xc241e8433d89d6) (w 0xeac27a8452902f 0x212e1c1831e907f 0x148a446c07f0135 0x197433b48998962))) (q (q (w 0x145c40086309137 0x227620583b09003 0x1c4244fc4050761 0xa240f548a181f2) (w 0x105429748a3850e 0x145c3ea8636914b 0x18de220849308aa 0x43213ec0cf04f9)) (q (w 0x9da3eac31f10f2 0x1352453c043008a 0x13d422b48a986c2 0x22b601d811e9157) (w 0x18de28584b10c6d 0x228a3b2c76509b9 0x22be16e82df055e 0x8e40f588a31071))))) (q (q (q (q (w 0x114a41cc8af048a 0x197431848af89de 0x226e44d863a8c63 0x1e62458c3f30879) (w 0x22ce16c82df048a 0x10f231ec6530c79 0x102c21e48b5881e 0xf9421c48b7870a)) (q (w 0x33c13b48b9880a 0x194c31948bb8376 0x47c011811a8c67 0x22f623d85088047) (w 0xb6416f82430f31 0x7460e88272917f 0x9ca455c8ab0755 0xeec1da48c18566))) (q (q (w 0x1c84258871a9187 0x231e180872c918b 0x232628a879109c5 0xa465c3830641) (w 0x142c46445618ac2 0x233618084589193 0xaf2467c07f02c5 0x110422a42bd8586)) (q (w 0x234614982708587 0x12bc29948d38376 0x179e2f485e691ab 0x2722f4c38309c5) (w 0x110422b48d78722 0xacc13a48d98602 0xec01f809491b7 0x18ee32e863a807f)))) (q (q (q (w 0x7a60f281e9051d 0x13cc13582930a5d 0x197607587bc851f 0x23760f582bf0a5d) (w 0x134a043c369010d 0xbac18844d3891e 0xba617482f885d7 0x74a0eac1a903a9)) (q (w 0x123c26a41d38352 0xc4624684aa85f3 0x6e2246c48d0959 0x123c45441a7834e) (w 0x123e24384a28373 0x70a0e0c1a50381 0xb8417941a5834a 0xb8624484c08387))) (q (q (w 0x12fa179c4890985 0x68c0d944a38912 0x12ae23788d88367 0x22fa13ec0d904f9) (w 0x11b431b44ad8316 0xd3e200834e897f 0xa0d1c1a30ef5 0x155c00144c18abe)) (q (w 0xe2ae80028987 0x78a052c5750149 0x16b40f144d58b56 0x78e2d881e28aaf) (w 0x9fa2aec5d304fd 0x17e4193427f8baa 0x15d62fe83268abf 0xc9a2d5c5ff064d)))))) (q (q (q (q (q (w 0x180c19b43278c02 0xcde30283368b5b 0xf721aac60706a9 0x196427d43dd8c2a) (w 0x1576339855c89f7 0xf721aac67306a9 0x199c13f43dd8ce6 0x16b633385ac84ff)) (q (w 0x15ca27dc66709f5 0x18a42c645738ca6 0x29631480a48b1b 0x135219bc629066d) (w 0x198426144d58cbe 0x155e33085568987 0x15e22afc6610abd 0x196c2cf45798cb6))) (q (q (w 0x169632d85a48b3f 0xa2d8c65b0bd5 0x19240f140038c92 0x15d6324857483c7) (w 0x186a2bdc61d0af5 0x187426045d38c3a 0x16ae30e85aa8983 0x15f22d4c5db0b51)) (q (w 0x176c2dc457d8bb6 0xcae19580128b73 0x4a2eac7090025 0x1c3400945db8de6) (w 0x4600883308027 0xcc2003c0070661 0x1b1c2ea400d801a 0x175636185da8663)))) (q (q (q (w 0x1c42009c6c90025 0x1d4c003800d0022 0x19f42e8826a8bb7 0x8b424985e88bd7) (w 0xe6418185588bd3 0x16b22fcc3a9075a 0x1274177806906f2 0x10441c2843480d3)) (q (w 0x16b63b9851c86f3 0x17f62f484930c9e 0x17fe22584ef0a29 0x1806121823703d5) (w 0xc9a301c0d10ab1 0x14aa1b9c37306f6 0x2aa302c4af07e6 0x1602055c12b01ee))) (q (q (w 0x9aa303c0e30006 0x3fc3f8461584b2 0x14ba30ec6ef0c37 0x10642ed46298842) (w 0x2bc2604637883e 0x110425884528c93 0x3400885d48ca7 0xae416d45d5800e)) (q (w 0x1e403880948cb3 0xdee1bd842e8cb7 0x180a32fc35109b5 0x122c28b460381aa) (w 0x142c4054661890e 0xba2339c7190ccf 0x1462361c33f0052 0x3f438846c98a1e))))) (q (q (q (q (w 0x40445046f381ee 0x82410585248e13 0x1dee0c086588e1b 0x14ba32cc53d0cb1) (w 0x160c19348a1858a 0x19660c086588b07 0xde01a803708ad 0x13aa314c2c50c51)) (q (w 0x122429148a9898a 0x110401b48bf8916 0x237e433851691b3 0x1542470c1f30a39) (w 0x238e2978533098a 0xeca472c0ff04f1 0x1bfc2ea48e787e6 0x1bfe17d88e68bab))) (q (q (w 0x1492323c6470945 0xe2404c48e78a26 0xc241b548e98102 0x107c0408389098e) (w 0x23ae29e87b2898f 0x123e2d58643091d 0xed2321c5d9054d 0x207421747098e12)) (q (w 0x16242f082d0903b 0x222e445811491db 0x23be2c585f50641 0x14f412282ad0a59) (w 0x23c63c58526848b 0x20ca1d9c2fb0765 0x142c41148119022 0x23d6262852a91e7)))) (q (q (q (w 0x174432048f78a6a 0x23ee163852e91f3 0x17ea427c84f05a1 0x1c9247ec3fd07ee) (w 0x1f1421548ff8842 0x240607f87bc8f8b 0x1122481c49309c5 0x1db413549058c5e)) (q (w 0x143428a49078bba 0x126c43482d49213 0x14ac10e84d290d3 0x1cc0a5421d8a5e) (w 0x132c163852c9217 0x243e03c8094921b 0x1122488c04f0225 0x9a2489c2ef093a))) (q (q (w 0x9b248ac299037a 0x13043018917837e 0xb8248cc5b30b5e 0x8404c42e18c8a) (w 0xce42ed40218136 0x246e11482d48c8b 0x118a48ec4170761 0x117628f846108ba)) (q (w 0x10b248fc37f0851 0x10aa490c1750702 0x33c138492382e2 0x12c42858792924b) (w 0x9162628244924f 0x1f2201ec03d05d5 0xea2494c3c301da 0x24b630f892b8ed6)))))))) (q (q (q (q (q (q (q (w 0xee13b803b0239 0x10aa497c4f10751 0x3cc1da492d925a 0x142c41086749263) (w 0x56a49ac7611267 0x14d4284493780fe 0xed41af82ea9273 0x3a408f493b876e)) (q (w 0x114a02bc057030a 0x10ba17fc4b305fe 0x24b2435c4e110d6 0x1f3249ec82309e2) (w 0x20dc28e493f8a7a 0x25061f9852e906f 0x25e230809708c5 0xeb24a1c36509a5))) (q (q (w 0x180442f49458602 0x35c2b04287850e 0x17ec19385f901a6 0xbf41a78354928f) (w 0xd3e3c5876b096e 0xeb41aac7b508a5 0x25263da8456896f 0x12b2338c67109b5)) (q (w 0x8544514287850e 0x60415c82d90a62 0xaf429744ad90be 0x253629c852e9297) (w 0x20fa465c0531195 0xc7a41fc76b0fee 0x112a4a7c83f0bde 0x24b24a8c44108da)))) (q (q (q (w 0x1472496c3f5072e 0x254e24c88470eea 0xeaa470c8e105a9 0x94412f495581b2) (w 0x256627f870692af 0x25324adc16b085d 0x2dc087495d8572 0x25860bb810e92bf)) (q (w 0x258e1fd829b0f05 0xb3c42ec85d0a49 0x195c2ef86750cc6 0xb9c172825109f6) (w 0x14c2173c29b0a16 0xe4421d46578996 0x25664ac870e92cb 0x1e22042c08502c5))) (q (q (w 0x102c2df4967877e 0x132420885308b7f 0x25ae29d87f892d3 0x2124b6c1870235) (w 0x105429840858826 0x1324211853092df 0x25ce1c3843c92e3 0xd7e1da835f076d)) (q (w 0x1f224bac3bd0769 0x18c08b47c98782 0x241c1684977830a 0x25ee257845292f3) (w 0x25f61e685450a11 0x10f24bfc19b0875 0x10c1da4981831a 0x3f41dc49838762))))) (q (q (q (q (w 0x261e02083b6930b 0x44a4c4c1830871 0xfec3e8498b80a6 0x263e20a843a931b) (w 0x14c24c8c40d0869 0x10da4c9c35906b6 0x9aa4cac3ed0306 0x3644cbc2510536)) (q (w 0x260620a89809333 0x17824cdc4830a11 0x1eb4294499d8fc6 0x267e039809c8f5b) (w 0x5c416849a1871e 0x269617583b09347 0xea20cc4190769 0x72c13b403b81de))) (q (q (w 0x26a60798274934f 0x47a4d5c1890235 0x1e1413649ad82ca 0x1c0088330935f) (w 0x5124d8c71f001a 0xbe24d9c3ed00e6 0x8cc3eb4215842a 0xa7c15087e08faf)) (q (w 0x1de62858778936b 0x114c22b820f0381 0xbfe23882fe936f 0x1db406c878504d5) (w 0xa040f549b98ed6 0x26ee0fa851c8503 0x87e10f836909a5 0x1dcc3f489bb04b9)))) (q (q (q (w 0xa6c1fd87e49377 0x12ac3da83ac937b 0x23b408747b58602 0x26fe1bf881c91db) (w 0x6761c8819d0135 0xea23e5c7cb0751 0x1314296485590aa 0x12bc1f985309383)) (q (w 0x27162e585249387 0xfec29149c78536 0xe0421749c98a16 0x27360b381149397) (w 0x273e23183611079 0x11724e8c3c70a11 0xa4c45249d3898a 0xd661ac843e93ab))) (q (q (w 0x14224e9c47b13a5 0x19bc41949d78782 0x13fc36249d98b8a 0x225e07688968d8b) (w 0x1b0a362c6c50d95 0x1b0e0a583a10a06 0x26ca1bcc53b06f1 0x11b432946cb8332)) (q (w 0x17a623985e88ca7 0x21024d9c0091275 0x8ac434484182e2 0xdc4200834e90d3) (w 0x1b1405a8648869f 0x19260d88260816b 0x26ba4b2c53b12c9 0xeaa4d7c76d0ed6)))))) (q (q (q (q (q (w 0x276e180839901a6 0x27761bf8493106d 0x1104229c30108a5 0x278606983a893bf) (w 0x2600480050199 0x3362af86170805 0x11224f1c3010755 0x279627a82ef092a)) (q (w 0x279e06d825904d9 0x1ed24f4c20f05e5 0x67c09047b5819e 0x106c2ed49eb8792) (w 0xe0434649ed8846 0x27743a149ef86fe 0x27ce267853293e3 0x10e24fac493124d))) (q (q (w 0xfb421d435986b2 0x83c27049f78716 0xae44524207840e 0x246e0b9891a93f3) (w 0x944483c907059d 0x7fc14049fb8536 0x1f640a281470436 0xd407041ff82be)) (q (w 0x148a070c26b04d2 0x218a10dc51107fe 0x1b142a942698d8a 0xe36280028503) (w 0x1582261c6c50985 0x1b142ac45538d8a 0x130636284c08ab3 0x16d22b0c6c50b65)))) (q (q (q (w 0x1b142d745b38d8a 0x135636284d48b5f 0x78a2abc6c50aad 0x1b142fc41e38d8a) (w 0x17e636286068b6b 0x180a303c6c50fc1 0x1b1448c46038d8a 0x1f8636289468fb3)) (q (w 0x1cba362c6c51369 0x1a62431c6a5077e 0x218e43183bd0796 0x246638a83c50d2d) (w 0x251e05f80c50e21 0x26d626085a70349 0x6ca4fec4c10ac1 0x218c48c459d8b3a))) (q (q (w 0x16bc2d281c09233 0x27fe1bf84e08383 0x20a2500c553064d 0x6f425e82a1138a) (w 0x76c01281d6897b 0x271605b86ae804b 0x97412f801d0345 0x8040fc82da8347)) (q (w 0x37e26180de83f3 0x8061fc83f50bf5 0x9aa15ec2bd0a65 0x1c7a501c25101b2) (w 0x11d4231471f89fe 0x26161868984940b 0x9da38fc71f0ea5 0x29c090475381e6))))) (q (q (q (q (w 0x142c3be40a7823e 0xece1d98458940f 0x27aa504c49b0c0d 0x32409049eb8192) (w 0x283606c89ae9417 0x2552507c0d90759 0x13ea508c26d09f2 0x31408b44fb8732)) (q (w 0x284e06d83a8818b 0x47a020c0411159 0xfac21d48ad81e6 0x285e14988e4942b) (w 0x1dac3c587630eb9 0x52401381469433 0x51e3e382ce804f 0x26920a4c7731065))) (q (q (w 0xa4c49247c79306 0xc1c06e88aa924b 0x286e0bb82d29157 0x25de05f80e512ed) (w 0x462452c2c51149 0x278a01ec3b7007a 0x1144c341198ed6 0x28762d9864a930f)) (q (w 0x181a50fc04505d5 0x1fec5014a21896a 0x9ac05081a28ff7 0x202c0df825104be) (w 0x1744285883110b6 0x19d43b9867d0b8a 0x169a418c29b140e 0x114a511c9b70982)))) (q (q (q (w 0x183431d875d09ea 0x28961fd89c90cee 0x289e1bf83fb0851 0x21de22488770631) (w 0x181a3e2c7c505a9 0x1612514c497092a 0x222c16a4a2b907e 0x1e0c3c285ea9117)) (q (w 0xa6c06c87d10bd7 0x206e40d88988f07 0x19dc27a863b08a5 0xc0425888991036) (w 0x28b605887d89037 0x283a517c2b105b9 0x94c12e4a0f87f6 0xff425d85229463))) (q (q (w 0x103c1dd84369467 0x1fbe07a87ee946b 0x1562473c29711cd 0x35c2a94a378732) (w 0x143c28b4a3981a6 0x28f628588989477 0x158251fc17705a1 0xc45084a41844e)) (q (w 0x168a019c0d90066 0x3fc4614a118aae 0x284650881a49487 0x291614e82970ac1) (w 0x1152457c8af0ef9 0x12c444c8a4789de 0x31603080c49133 0x16ba524c0dd0ab1))))))) (q (q (q (q (q (q (w 0x6fc4554a4b852a 0x38400185809157 0x160620a896481c3 0x1054162853b0a61) (w 0x127c28b4a4d898a 0xf941f685d4949f 0xa962eb82a48bab 0x1492528c4db0e9d)) (q (w 0x4b40ad4a538536 0xc9c181855294ab 0x29660d7826294af 0x234e44c88d30fcd) (w 0xaa415781a903d5 0x296e38f827504ee 0x14a2288c511064d 0x1e40234a5d8972))) (q (q (w 0x11d42628460808f 0x1de108807694bf 0xeaa052c0db0149 0x1314502421181b6) (w 0x2986159852e940b 0xab230ac0db0c29 0x1c7c0f542ad8e3e 0x1e6638f879883d7)) (q (w 0x156a42fc71f10bd 0x1c7c451455b8e3e 0x22ce38f88b29147 0x1a46ec71f11b9) (w 0x1c7c30040078e3e 0x3638f800c8c03 0x912008c71f0021 0x1c7c41c42458e3e)))) (q (q (q (w 0x252e38f894a9073 0x12b2143c71f050d 0x1c7c3eb44ad8e3e 0x7fe38f81fe8faf) (w 0x37a15ec71f0579 0x9c206fc9590142 0xa642b0471f81f6 0x299636280cc94c7)) (q (w 0xab2533c4af09d5 0xab616c82df047a 0x181a026c04d063d 0xc942014a699376) (w 0x1f5c16b43238646 0x195e1638656864b 0x26da3ebc2c703d5 0x13cc12e4037806e))) (q (q (w 0x27ca536c51914d7 0x61434049f3858e 0x1fc04a4a6f82fa 0x12e025811294e3) (w 0x7aa539c53f14c1 0xc9215dc2c10576 0xd842954325825a 0x7fe09581fe94eb)) (q (w 0x9d253bc1af04b9 0x9f6067827d0f72 0xbcc4f482991051 0xaa615481ea8f73) (w 0x18540d2c20d0349 0x3940ff49e993ce 0x29e611e879883ff 0x7fa154c2af0551))))) (q (q (q (q (w 0x7d412e400f801e 0x29ee1c2843a83ff 0x7aa41cc5471071 0xc92430c2bb10c2) (w 0x1c3416743259146 0x151c125885e94fb 0x12e625c84dc94ff 0xa8a540c1830d59)) (q (w 0x75a541c5570bae 0x26aa542c025034e 0x3d438849ab81d6 0xaec13a4a8781f6) (w 0x273e4e784669513 0x6e42314a8b88fe 0x2a2c4538466951b 0x87c0b048a788fe))) (q (q (w 0x22861f988a0951f 0x1a3a548c7911015 0x3a43884a9380a6 0x176a54ac0e501d3) (w 0x193254bc387071a 0x5e44e54a99907e 0x25264a489549397 0x1a3a209c4130bb5)) (q (w 0x16432d4a9b82ea 0x120c2a085088cb7 0x219e433880a953b 0x2a7e23f84cf08b9) (w 0x2a86331878b140d 0x12e2551c5e70ca9 0x12408844b98e1a 0x196e11f865a8e1b)))) (q (q (q (w 0x2822019c0330225 0xfb40084a098932 0x2a8c1694aa587ca 0x2a9e1f9895c85a7) (w 0x2372477c8ef0225 0xf3454e48fb91f6 0x101c20885da953b 0xa24265855a9553)) (q (w 0xa7453e42899146 0x2aae072801294fb 0x1192556c04f0221 0xc043294aaf895e) (w 0x100418284b69563 0x229e0e588a69567 0x97a55ac1730d1d 0xc044a747858f0a))) (q (q (w 0x13f437c494f8962 0xdfc3d4875c956f 0x1d7427783548f53 0x176a1aac81b0602) (w 0x1e344c64ab9870a 0x8b4445498d9066 0x10fa445c17300a6 0x11fc2844abb8716)) (q (w 0x262620a8988957b 0xab255fc12f0289 0x802560c1931146 0x8cc16e4ac38b4a) (w 0x250a15bcac1056e 0x23045308887038a 0x69e01281a6910f 0x28020c9c193056d)))))) (q (q (q (q (q (w 0x1f9a15bc307060a 0xbec557489b9136 0x280600c831c9287 0x27f22b5c56b059d) (w 0x298a4fec2950532 0xaec13c4a61852a 0x298e2e8899684f3 0xd52557c3cd0879)) (q (w 0x29e416c43558962 0x2b060c0885f14f3 0xb7e0c78a7905bd 0x44253cc4710df5) (w 0x20c0f54ac590ea 0x1d0c23987568107 0x1fdc3c58898958f 0x2a3654684669133))) (q (q (w 0x2232564c4710e95 0x5a4359423b8476 0x250e0dd8942911b 0x254215fc2bf0fad) (w 0x3ac08f47658eca 0x2b2e12986068faf 0x97a510c4b31441 0x51e128829b028e)) (q (w 0x2792498c3bf1261 0x14fc4fc49e588e6 0x16060c68580959b 0x20e2052c2590149) (w 0x121c50442598336 0x28262438a289073 0x288215bc2e3056d 0x11c440d4a218912)))) (q (q (q (w 0x9f6132827c9037 0x27a2192c1810649 0x11c41aa40018002 0x1d96236876486ab) (w 0x9a2144c53d0511 0x11bc4ef4269917e 0x2961cc80a4917f 0x3a32dc17f0cb5)) (q (w 0x147c13e400f817e 0x5cc029811484fb 0x104e204841293bf 0x233e15d88cf10c1) (w 0x43a47cc8f908ad 0x1ff42c249e982d2 0x287650e82f28ffb 0x28a60b881770d21))) (q (q (w 0x3644a484f71105 0x60c209843a9293 0x1dac2c48032959f 0xce2ee85e10eda) (w 0x265a568c1950011 0x1dfc0874ad3819e 0x43a3bfc39901a6 0x291416847678ece)) (q (w 0x2b5e3af810e95ab 0x2b6603580cb0295 0x190a56dc08102c5 0x20f423241e383c6) (w 0x27a449282d088cb 0x8ac522464382d2 0xcda492c2d105aa 0xcde24a82ef06ee))))) (q (q (q (q (w 0x16d41cb89e50bf5 0xce417444958752 0x2b76129825e85d3 0x1f2a56fc3991369) (w 0x283c4d789439286 0x15b6061856c941f 0x2b7a4d8c3871361 0x26e44d783a90542)) (q (w 0x2b7e06c89590ed6 0x2b8613181ef05a9 0x3643b5878b141d 0x19f42934a0f87f6) (w 0x192c3dc4ae38ba2 0x2b9601c83ac8f73 0xc8418f82ef14ad 0xb8c17283a694af))) (q (q (w 0x16d41a6864685c7 0x1da2172c3ad0f96 0x191e06b804f0606 0x1f2c1d482130ec5) (w 0x3644de42e585ca 0x26bc5728ade8ec7 0x1f924dec76b01b2 0xa6c4cb89630b96)) (q (w 0x1e2c17247e587f6 0x5cc4c542e58ed6 0x2b7e05b86bc92c7 0xb2c2908a0909b9) (w 0x132290c29d052e 0xe5c1d4404d8706 0x2f2572c3ff1413 0xa064ac82810aee)))) (q (q (q (w 0xea22bbc3991425 0x37e14080df0732 0x3a606080c901d1 0x4a509c0bb0c91) (w 0x21d44ab40138182 0x16f2574c10f15cf 0x94406c816b016e 0x1fa43b5878495d7)) (q (w 0x1e1608785870b0a 0x9cc13a81bb0f69 0x214e429831e8f6b 0x220c13684f511f1) (w 0x23d2441c94909f2 0x22ec25548f9880e 0xc043b587f7075a 0x252615c89709177))) (q (q (w 0x220a576c0d915d1 0xcbc501488381b2 0x2bbe362826a865f 0x278a53cca790e01) (w 0xa4c4e14af189f2 0x1adc0b5869e9387 0x2bd61ba842e95e7 0xd5257bc5770501)) (q (w 0x29821aac81b09e2 0x206e16a82d10456 0xc1625983050f39 0x128e29182130945) (w 0xc9a291c16505b9 0x3240094af986ea 0x2bee00e82808027 0x125257ec5ab1035))))))))) (q (q (q (q (q (q (q (q (w 0x36c524449585fa 0x122445f87469493 0x121c2448a5095ff 0x157c10782e094a3) (w 0x83e57f88bf0956 0xc7c18c801b0385 0x130c1cc821085c3 0xc7c00d80550ade)) (q (w 0x256418088ab0632 0x1561bd8afc8037 0x154a108c0d912bd 0x190a18cc0b90162) (w 0x292448b437b816e 0xa5453085af0982 0x35c18383ac8adf 0x22ae1cc89e08c87))) (q (q (w 0x245e18089db1445 0x257e06b8307107d 0x1fdc41f826708b1 0x130c05a888e93c3) (w 0x21b2511c5a30b4e 0x12541d6486d8492 0x2d444784c0892b 0x2860508280816b)) (q (w 0xfec37d83550e01 0x223e1f9894c8503 0x187c3b587f7122d 0x10b448bc04f00a2) (w 0x202257ec301103e 0x20263da88bb0526 0x2c060b881790d01 0x48408d805d1555)))) (q (q (q (w 0x4e0c280570026 0x144e289829f0a4d 0x3744da81b104b9 0x1714414861504d6) (w 0x2702555c2510ba2 0x10ea4e0c2b30a7a 0xdfc5284b038332 0x287c1384a518e9e)) (q (w 0x1cac48086ea943f 0xeec1d84b058eaa 0xa4c1f98528960f 0x14a2584c271076a) (w 0x12242458487100a 0xed2402c9a90526 0xf14079880507e6 0x25fa402c6eb0ea2))) (q (q (w 0xf041da497f8a8e 0x3fc1da49a981fe 0x1cac4d48750876b 0x26a6395840f0dd6) (w 0x1c723bcc4870ef1 0x1de41f980ff12ea 0x5dc30d86fc8ef3 0x26a439b87510ef2)) (q (w 0x1cac58288050d42 0x5ac411472b8dd6 0x1e2c337885c8ef3 0x97c0a385bb0b8a) (w 0x19b20a3c50b04a2 0x1c5c402c8331086 0x20d2421c71702e2 0x3ac4d3871b1432))))) (q (q (q (q (w 0x26cc198483587f6 0xbaa42ec06100b6 0x1aba20fc3b7083e 0x5f437a86891086) (w 0x21743eb879b030a 0x269c38b88350e2a 0x197439247d781d6 0x1c8454e87d6906b)) (q (w 0x6ec27e8719097e 0x204c13b87250526 0x3ac4d3871b0f7a 0x1ef62418938897f) (w 0x254445f81af1441 0x182c307862f0c7a 0x28ec278850d0756 0x244c18084930a2e))) (q (q (w 0x146a3ebc6630c5a 0x137a409c25f0f5e 0x260c17548439546 0x26a6017811490bb) (w 0xbaa582c0530d11 0x25ca585c357001a 0xf9c43949738816 0x126c24981a290e7)) (q (w 0x6fc1838882961b 0x220e5308906860f 0x11652f80451409 0xd5206fcaf701bd) (w 0x23c42ee435587f6 0x241e4d386d091e3 0x241a502c8a30d5d 0x12fc368490781d6)))) (q (q (q (w 0x2bde1c0881e897f 0x2242587c3fb1069 0x241c38d881f08de 0x7f40c2809c9623) (w 0xe04344806303ba 0x6dc38c41fd86da 0x187c02488bb03ba 0x1c6c180842d1622)) (q (w 0x120c0fe8b0f120e 0x25dc34441b78da2 0x7f60b881790d5e 0xcc245dc6c71511) (w 0x5c40fe86af018a 0x9040db40c582ca 0x9dc0e488bb018a 0x1bd2062c6d101d6))) (q (q (w 0x31607580c50fe2 0x74c01d8ad10081 0x2a7413a8277042e 0x31438b403b879a) (w 0x140448380eb0076 0xec48c84be8077 0x143441c403b820a 0xd5441a40418a1e)) (q (w 0x414483871b1232 0xf3438b803b0e42 0x181445f403b897e 0xc043b587f7075e) (w 0x11bc22087d6818b 0x74e28086da836f 0x83a0fec5371149 0x1fdc48989e307b2)))))) (q (q (q (q (q (w 0x16141a3862f0ed6 0x1da408988530b0e 0xc042378441089e 0x1c6c45386d0841f) (w 0x1fdc4db42178746 0x110442981b7009e 0x28e40e9830108de 0xfd410083270b4a)) (q (w 0x2bf417882ef07f2 0x5dc249837f10ee 0x1c1c29a880d0e42 0xec34b82650e3a) (w 0xc0423784410a3e 0x5dc4508afc83a7 0x221c39086f506fe 0x99438386d10f7a))) (q (q (w 0xe8c1e887170d2e 0x11bc0e9844f0076 0x7f438b82170882 0x5dc40441d38e32) (w 0x7f61fd803b0d2e 0x7f437a82b10f69 0x74c39283fb0e32 0x20fc0db41fd842e)) (q (w 0x11bc3838721118a 0x18e20dbc71b0602 0x90415d42178292 0x12ac0dd8273004a) (w 0x1c6c36381b7042e 0x1df42908112804b 0x15141248a2e836f 0x1a240c681b70dea)))) (q (q (q (w 0x154c027894f0706 0x278c27889e5064e 0x1934308867913b6 0x18f41ff85850c5a) (w 0x12dc559883f0c7e 0x120c39088c51562 0x1c743838015004a 0x33c38b803b0d2e)) (q (w 0x1c6c180846f0882 0x5407d8330802b 0x7f40e987250e32 0x229c28086db0da2) (w 0x12aa00ac6d10746 0x9613b81bb042e 0x1c6400a89a70e36 0x5636881d30e4a))) (q (q (w 0x1c9438c80f50049 0x269a012c01503a6 0x9438d40fb81ea 0x56368801501f6) (w 0x278a012c251065d 0x16143f4876b0f2e 0x3ee05b89e90b0e 0x6de36684ff0d8d)) (q (w 0x26520e9c4ff0661 0x2c4e741fd871a 0x107c498400b8352 0xbaa0d4c3bf01e6) (w 0xb4c4ff421786ae 0xcbe32f860685a7 0x8ba198c2fd0759 0x8ba1d7c5570b6e))))) (q (q (q (q (w 0x15fc50d43d98b72 0xfac1d0441f84d6 0x148620688c2897f 0x10e22bfc18f1169) (w 0x2a4426e45b98676 0x124c23684b10a16 0x18b61f184388c0b 0x18fe116817305a9)) (q (w 0x197e29f818f131d 0xec2363c0ff119d 0x9444bc46cd8782 0xc4e18984488db7) (w 0x119c230821905f1 0xdfc23889f48433 0x112603f88a285f3 0x29aa3bec42112b9))) (q (q (w 0x237a3dac85b035e 0x114a3ebc62f0ee6 0x72c24244538962 0x12fa234c46908c2) (w 0x74c38844858792 0x12fe202898283a7 0xeaa3f8c53b11e9 0x29742b043ab89e2)) (q (w 0x2c42614809948a 0x216e29b8988906b 0x221e3f4877314d9 0x22860008ac30aed) (w 0xd7604e835d0129 0x221c31048a5832e 0x298245dc847114f 0xdbc3f548c38452)))) (q (q (q (w 0x1ff408948df87f2 0x209a3fec04f037e 0x82c22d48f58b8a 0x173420f84f50c7a) (w 0x6f448a829904de 0x13cc405426f81b2 0x18cc2e2866b04ba 0x107e24989510c6a)) (q (w 0x116e23083650761 0x118602780350225 0x13d61f783e7000d 0x2aea31ac3091139) (w 0x2dc131489d87d2 0x35c025823084c7 0x15842ab84c10b6e 0x12e16a82d10412))) (q (q (w 0x3a483c20903c5 0xa0c0a5400f82fa 0x5b416a4283828a 0x12160638484929f) (w 0x145a4a8c3fb11e5 0x88c16e82931542 0x181628584930c0a 0x25ba3e8c9330fa1)) (q (w 0x13bc4824933895e 0x241626d87930c9e 0x1e724aec0ff134d 0x19a43fb86310626) (w 0xb72189c4410cc6 0x1084475479d8316 0x15a62b486dc92ef 0x22f236ec37f09b5))))))) (q (q (q (q (q (q (w 0x79454248bd8a86 0x202c18987929313 0x266a189c4930a16 0x17ac3b0498f8a86) (w 0x265609781608bd7 0x8e645982391145 0x17aa459c85f0302 0x10ba2f5c3fb01b2)) (q (w 0x217448e499b95ae 0x144027855890bb 0xb5c2248160923b 0x297c022883c8893) (w 0x269e5478532808b 0x12c43fb878b115d 0x1e063c08a52915f 0x149a4dbc0390381))) (q (q (w 0x5fc36344a38946 0xff41b784288a4f 0x273e18683b68d8f 0x17ea4f2c0f904ed) (w 0xfec25d875d146e 0x1fd606387f493eb 0x17ea438c3e710e1 0xf9c55f49ff8c06)) (q (w 0x262e0ba898a9437 0x219204cc0790131 0x8de11b86011146 0x10da197c227065d) (w 0x11cc48248658332 0x2e441a49058926 0x28de076879a906b 0x5fc30082ab14a9)))) (q (q (q (w 0x21ee43d81108557 0xbc41cb88d913e9 0x244c226875d075a 0x19dc317860d0c76) (w 0xc0422083fb0cea 0x2802226c46f144a 0xd41cb89f505e2 0x1d7445f83ad1226)) (q (w 0xc04226846f0956 0x183433a862f07f6 0x110433b863b0fc6 0x18ec4ac844f15fe) (w 0x1bc1a1444d8cee 0x11dc36c460d85ee 0x8ac0f1447788f2 0x32438841e3844e))) (q (q (w 0xcd430344798182 0xb54168851d0412 0x273231dc8e10d92 0xe445814675816e) (w 0x23660cc89648cef 0x69613581a504d9 0xf6a4b2c97b0a65 0x176a4bdc7610426)) (q (w 0x5821f1c3e307d2 0x14f44a449cd825a 0x27d62078a429293 0x20c23fac3c90fe9) (w 0xc2422d42e785ce 0x114e238845288b7 0x237a418c17f119d 0x65c11b48cf85fa))))) (q (q (q (q (w 0x16d617185b4846f 0x1ff201ec35f0079 0xb8c24a47fd81aa 0x1256330863a85c7) (w 0x1fc231dc53b11f1 0x1c0e948df882a 0x2806097812b11f3 0x192c19383ff0945)) (q (w 0x143428c45118a22 0x52c0fd802a9487 0x7ee19d83390506 0x29561f583c710b5) (w 0x299252ec40d1305 0x255450183a90696 0xd2e06c876d0ed6 0xea620785b91169))) (q (q (w 0x22d61c3840b086d 0x1162366cb0b0d99 0x18b2109c20d0426 0xcec21e44598812) (w 0x21e4088462d8872 0x1f2243cc0531196 0x19e43c047c9819e 0xa6c320863d0ba2)) (q (w 0x1e06076811e8cf3 0x255609783e507c1 0x269a2b7c9150add 0x131404b412f825e) (w 0x299620d852e934f 0x10ba454c53d1151 0xdce21583f506e6 0x80e10183410919)))) (q (q (q (w 0x253a1a0c3fb12f5 0x1f7c489448d845a 0x1e0a3efc49306ee 0x95c4bc494f87f6) (w 0xce06c803294d7 0x1db43b5889304d5 0x29b617b83a09127 0xd8a542c17113b9)) (q (w 0x13c4410436382e2 0xe5c3e048218c42 0x12d44354a8987ea 0x91e0388246896b) (w 0x10b2547c4cf0441 0xd7c50f4a9186de 0x10a419a8514943f 0x135614c84d4866b))) (q (q (w 0x219228ac0d51559 0xcb410e486587d6 0x13840f983ae843b 0x104453d43af89b6) (w 0x185414c8a4a8823 0x16842cf857b017a 0x29c22bdc01d0366 0x22522d0c8a3046e)) (q (w 0x24dc451461587ce 0x123a44ac17f0282 0x228a49bc607044e 0x1e644e642b5856a) (w 0x74a121c6010486 0xfa45364601939e 0x3c607889ce87d3 0x23f211cc23910bd)))))) (q (q (q (q (q (w 0x10244aa49cf8c06 0x66c1f5843892ab 0x57c1b3815a9497 0xd9e12a84fa82b7) (w 0x3e608080f903a5 0x15a2080c9c50ad1 0x1ec11044fb8a0a 0x210c16a407b839e)) (q (w 0x141601d8696839f 0x210e12f80b10345 0xe4a453c8a70855 0x13cc28b435b86b6) (w 0x2a860c1828294f7 0x2ab656c856d03a5 0x1b82558c17713b9 0xc2420e4ab389fe))) (q (q (w 0x10761c6843e8613 0x141255dc6711391 0x13c44094abf89fe 0x29ec12f481389f2) (w 0x74615781d094f7 0x17ea07cc0f90c01 0x2c4084891d119e 0xabe2a983728213)) (q (w 0x1c52300c2b10e3d 0x13f427f8015802a 0x2acc4ae8ab30e3f 0x1f4c3b0495d8cca) (w 0x151455e47d3947e 0x2822568c3c11587 0x8cc0eb4a0987ea 0x1dcc4334ad7838e)))) (q (q (q (w 0x27a2433c4930c5e 0x228452b4afd81b2 0xbbc3b6876b0bea 0x44c47785850b16) (w 0x3644ac88cf125a 0xcc619887e08b17 0x169c087876f0349 0x9444ac85ab0212)) (q (w 0x42602780d9119e 0x1dbe12885c304bd 0x1e00384f514d9 0x7bc2d983730095) (w 0x177412e866105aa 0x1fa43b9858d0f86 0x5dc2e485cf0eda 0x1462025c0b90162))) (q (q (w 0x16143b9876b0756 0xc401c81130b0e 0xa54025826d136a 0x3644ac87fb0532) (w 0x2e4058825102ee 0xc6227895d0c4e 0x3640188ae712c1 0x1c82018c62712ba)) (q (w 0xa54535404b89fe 0xc601885c686e7 0x13d605b8ae70421 0x13d435788a31581) (w 0x5ac50282ac89eb 0x15a454f84f502ca 0xc429c850109fe 0xc64ae84e5036e))))) (q (q (q (q (w 0x1c6424984730db9 0x13fc3128651055b 0x11fc04b84af09fa 0xdfc553842889eb) (w 0x13fc4e9872109ea 0x89c555857a89eb 0x17444ac822b0596 0x37418183ac8597)) (q (w 0x49c287855c8a03 0x15f400080bc8abb 0x1ee426f45698b52 0x19ac16585690ca2) (w 0x126441b851d02e2 0x97c12e801d0ba2 0x15a2165c2510b8a 0x16ac193881b02e2))) (q (q (w 0x25641fc83f50596 0x97400e85d10bce 0xb2e12885c504be 0x1e2c23184af14a5) (w 0x20cc40386630376 0x257426fc2510a16 0x140406f456988fe 0x1714165876b04be)) (q (w 0x37e17886550c9a 0xdfc2578905055a 0x246438b845d150a 0x13f4284830f0e32) (w 0x1c744ae8251089e 0x15a427289d30096 0xab623f856309fe 0x374165c01d0981)))) (q (q (q (w 0x97412f8a7714c2 0x1714414826d13ce 0xc3e12889590ba2 0x136a283c5070559) (w 0x11cc542890501be 0x113c249825106fe 0x1c5c04b84af0e3a 0x13f438c82ad0a6e)) (q (w 0x13944e9804b09fe 0x37e4ae847f0ad2 0x141c06f87890e29 0x158c27f856909ca) (w 0x12bc04b40df8b8e 0xdfc2398abb055b 0xab44e445078926 0x139441986630f16))) (q (q (w 0x25f438b871509ea 0x1a5c23f80df0dea 0xdfc2398792855b 0x12bc025850b0926) (w 0x25c45e880d0e32 0xab41e2850909fa 0x1a5c37a897d0e2e 0x37e27f80df08fe)) (q (w 0x265a156c4fd0d69 0xfcc06785290b96 0x13d614d83b1076e 0x2622294c0cf0771) (w 0x8640dc821508be 0x37e06f86648373 0x85614d82991439 0x8661e685b9155d)))))))) (q (q (q (q (q (q (q (w 0x117e2468aa30bd1 0x582246ca6104d5 0x23e22b4c07f058e 0x2a941f2800d801a) (w 0x4400643ed87da 0x460cc841c801b 0x4445c89730019 0x117c35740118332)) (q (w 0x5140358394883b 0x2092002c0051402 0x16a6285857d86fe 0x16e61fa850d0eed) (w 0x14444288750c91 0x63c1d445cb8172 0x142c4e38996831f 0x165409487fe8bd3))) (q (q (w 0x34406a80170006 0x454087813f0276 0x1e542e1858d0b32 0x2dc4ae825112b2) (w 0xe06f816b0b8e 0x2b4437a87c913d1 0x2dc38b87150da2 0xc3ca85c30b1a)) (q (w 0x37c4ae85c704a2 0x4a656186d0802f 0x6e200bc4ff002d 0x150c11c445b88b6) (w 0x19bc2ff42398302 0x9742e085c50c66 0x163c48881a48b2b 0x12bc26d86550ba2)))) (q (q (q (w 0x16bc2d286030a66 0x11cc2498595035e 0x23fc4d3872106fe 0xa5414d829909ca) (w 0x172c4ac844f0526 0x171c38e825102ee 0xcba2e0c95d01be 0x15ac2168a3b1212)) (q (w 0x5dc1bf849312a6 0x178c32885df0ee6 0xcbe51f85e50f86 0x142c27288ff11ed) (w 0xcbc39085190ad7 0x1f3c0d7871d12b2 0x1dcc4ae825102ee 0x171c06f8a3f0bbe))) (q (q (w 0x1c842b5884e865f 0x1f3c1978473088e 0x37c0bb895d04a2 0x11fc2e0432f8b8e) (w 0x13fc38c86d1065e 0x116a197c62709fa 0x2af445e80970a72 0x171c12d866508fe)) (q (w 0xc940c08160888f 0x19f429282930d5e 0x9b2192c50b0ba2 0x119c0dd83250a52) (w 0x205c1b2836909a2 0x94412d81050372 0x6e625781b7084e 0x25720d3c1a715ad))))) (q (q (q (q (w 0x13fc2e380df0372 0x6e623f84e5088e 0x7940e38233034d 0x228c0808956834f) (w 0x6e404b432584b6 0x217c357409788fe 0x6dc04b85430496 0x1df427f86d109fe)) (q (w 0x25e00b832f09fa 0x1edc27f83c10251 0x6e627f86ae8253 0x137c2ea8a810871) (w 0x11ec2a0840f0c6a 0x6e41e085c712ba 0x19bc0838a62865f 0x124c0a38673109e))) (q (q (w 0x1bd414d87190e42 0x37c4ae850b065e 0x216a094c1290b8e 0x4a4272830907da) (w 0x1edc27f81b90782 0x1c5400b809709fa 0x1ebc4ab401789fe 0x82c2b040978a2e)) (q (w 0x1ed451d84db09c6 0x17343f487730ca2 0xa1a094c4930b92 0x4242c541478a72) (w 0x36449682510b96 0x1b5455d80308213 0xc2600b80df0912 0xbbc42388670c41)))) (q (q (q (w 0xc24084432f88e6 0x5c2e3895d089e 0xcbc1bf84730926 0x11844da410981be) (w 0x2c42e8858f04da 0x78433080970cde 0x9444ac844f0916 0x5c2e3895d01b2)) (q (w 0xc5c3eb41e181be 0x168c0d285c90252 0x43c02788350982 0x11cc24989590226) (w 0xd2a184c2510b96 0x202c17784f10a1a 0x1fa43b987d70f6a 0x124c4ac85870b0a))) (q (q (w 0x2c4184431788e6 0x78406c8317021e 0x94422785cb0212 0x171c4ae80df002e) (w 0x13fc38c41098926 0x42608481e189fa 0xc2605b8ac50f29 0x26642f484d90849)) (q (w 0xc5e28580d913f6 0x5c06f85070061 0x6ec5668a8c8063 0x135c06c825104da) (w 0xcbe12d8443034e 0x17243f4832505bd 0x96c2a281a7065e 0x5c0db895d0b8e)))))) (q (q (q (q (q (w 0x1edc0f0844301be 0x136c1878654834f 0x10ec545836d0376 0x237425783ed0cb6) (w 0x117454f84cd0a6e 0x1abc34484e5082a 0x1bd40b48173062e 0xe8c06f895d034e)) (q (w 0x5942e381b7002e 0x78423984930212 0xc427f871d0f6e 0x1392018c66503c2) (w 0x1b4c35486d114aa 0x171c0bb8169062e 0x42400b80df12ba 0x1b420d3c03108fe))) (q (q (w 0x1b3a16fc47f078e 0xc423f81a7159a 0x25e05b8096862f 0xd641d083390019) (w 0x1b441f58459087e 0xbc44de4325815a 0x1a0c43d88790b0a 0xd641f9800d071a)) (q (w 0xfac5258459087e 0xc94368847301b2 0x139428580970d52 0x113c2a282df062e) (w 0x4240b2895d0b8e 0x78424980df002e 0xc423f81a70d9e 0xa440a384e485bf)))) (q (q (q (w 0x5ac0ba86a90d06 0x69c36782df0da6 0x4240db803108fe 0xc60f080df002e) (w 0x37c082847f1099 0x1b5a084c0170746 0x51e018847b08fe 0x228c12e81ab15ad)) (q (w 0x1b5c4c5868d10da 0x36412887010d76 0xc2e3803112ba 0xe8c0a3800b01be) (w 0x150c0844003802e 0x16d441781a48213 0x69e06c8051009e 0x786257834508c9))) (q (q (w 0x215c4e485110376 0x184401683030cf6 0x16cc2d785b50ab2 0x3641d18959089e) (w 0xcd42f582a1053e 0x187c1fd850b0cc6 0xa4605c80b1141e 0x4420ffc1ff0a2d)) (q (w 0x3642278291034e 0x168c2d7858507f6 0x198c2dd81ff0aae 0xa84128850b141e) (w 0x1bf40d3c5eb053e 0x1b540d34291929e 0x16ec00182910212 0xa4c0a38a0f0b0a))))) (q (q (q (q (w 0x171c213894f0bd6 0xc400b80df12ba 0x27427e82028007 0x2c14126839109da) (w 0x150427f80df0da2 0x43c0b281a78092 0x5c4ae80d90222 0x60c0d3420381be)) (q (w 0x171c12d80df0202 0xe4453341a789fe 0x27ec34485e90446 0x29fc368429182e6) (w 0x44c14882df8dea 0x96c1018101034e 0x37c4ae80d90b8e 0x5c1d1800b09ca))) (q (q (w 0x1aba080c54109fe 0x1db43ca899905be 0x4042c385850fd2 0x25742e3825109fe) (w 0xe8c00584e501be 0x5242e4400b802e 0x1b4a080c6f71332 0x171c00581010212)) (q (w 0x139400180df12ba 0xc40254003802e 0x12c4e981470006 0x29d43e340038062) (w 0x1c9a005c40d0762 0x124c28e4017881e 0x10f40ca83f08063 0x37e1968329086a)))) (q (q (q (w 0x2112080c29b0db5 0x1d92084c2510536 0x51e1158497035e 0x8720d3c29509a9) (w 0x28f2101c003080e 0x3b44b6421d9056 0x65c127899e8523 0x108407b855485bf)) (q (w 0x2b6a07bc1810572 0xd6c29943178846 0x14405c8110864b 0xd2e5218494865f) (w 0x2a421adc42111f5 0x15942c3436587f2 0xcb420b885c86d3 0x105e1b4811487db))) (q (q (w 0x2b2c12f442582ee 0xb4416a820915c2 0x12741be88368413 0x238424e857a86fb) (w 0x1dcc2b288870a3a 0x18ac31085e70ba2 0x14d44b84435885e 0x5c427988448873)) (q (w 0x3241f4443b9082 0xb1453243e98792 0x116e1c689b0888f 0xa2a0f3c25b03cd) (w 0x96c0f4428b84b6 0x2612d800883d3 0x7ea141c25b0505 0x96c55041fb84b6))))))) (q (q (q (q (q (q (w 0x11761c7809c84b7 0x1c8c232c0030e35 0x11fe029867488f7 0x125e1f383ef0019) (w 0xcaa24ec50b0ffd 0x57c2ed80790256 0x2a1c097831702c6 0x107a097c1b7058a)) (q (w 0xf9446c432b835e 0x2bc3bf43e5880e 0xf7e27883de815f 0x101e3f4877314f5) (w 0x107e27985670f29 0xeb226ac18313ed 0x1e2c3b589af1286 0x1f343be884c89b3))) (q (q (w 0xae44a682dd0862 0x14f412584830f7a 0xd62218c7230e4a 0xfc6194832d07e2) (w 0x167209bc1370e5d 0x5e416941a7834e 0xfec3e542d3845a 0x1b6226fc78b0ed6)) (q (w 0x14ec4b444e58cca 0x1cc02e81fa8a0f 0x9740fa84dc80bb 0x7bc41341f58456) (w 0x9761b884da83f7 0xf0444f84bf05d5 0x12fe1038a4685d7 0xbae001832d05d5)))) (q (q (q (w 0xd2a196c29b1345 0x23416a4347868e 0x8cc272408b8116 0x8ce4a2872e811b) (w 0x1d9a1a5ca9909b5 0x3c388451181b2 0x17c02c8710801f 0x1204272452989ca)) (q (w 0x72e0e584e48903 0x20da2aac40d0fe1 0x18c272456782de 0x1496338852480c7) (w 0x2b6a23ec47d09c9 0x774272456b830a 0x15ee02d84e483bb 0x74a0e6c1cd09c9))) (q (q (w 0x1392011c02300b6 0x289423d405b838e 0x2a7427241c7918a 0x16764c784e48b17) (w 0x3b451b89b30045 0x8e1e28003030e 0xf1400180e71365 0xa4c0b281f881cf)) (q (w 0x1d8447984e70ab6 0x289422683fb095e 0x2a7412589190e2e 0x414218898f0906) (w 0x1c6423787210a86 0x224422184e508f6 0x18144fc872483f3 0x7e416487f30e2e))))) (q (q (q (q (w 0x10c623d84fd0e32 0x2774124816f0d11 0x1c940c986af0f9a 0x13940db843106aa) (w 0x11ec27e871903f2 0x8e01181368327 0x8a0c9c4e50326 0x11b426b8003038e)) (q (w 0x13f438c81f909ca 0x20342a2871708f6 0x8e27f82c90326 0x114122835709d5) (w 0x11d429e8a5f098a 0x64e0b58824808b 0x2820e3c499124d 0x2b8c3c340a1803a))) (q (q (w 0x28a4446869a83f3 0x10c6031811686af 0x113633f81770d15 0x11d60b981790d35) (w 0x1a920e4c1c909c9 0x264223dc6bd02d2 0x76427244e78a76 0x120e24184e483b3)) (q (w 0x1132101c5370405 0x11b4182444d88ea 0x104629d8410860b 0xb7a003c0cb000d) (w 0xc47142df871e 0x11a6001846888eb 0x123a2adc4890f4d 0x11cc3ef448f890e)))) (q (q (q (w 0x17060bf8aac8b47 0x2252121c1810485 0x122410a45d5856a 0x17fe2858a7c842b) (w 0x11222d0c18b0b41 0x7cc49b44498316 0x18ce12888828c0b 0x139211ec23d09c9)) (q (w 0x904272423f847e 0x6d60da84e48483 0x1392124c24909c9 0x934272424b8496) (w 0x8d611a84e4849b 0x1392030c06109c9 0x164272405f80be 0x7160e284e480b3))) (q (q (w 0x13920ebc1d709c9 0x72c23341db83b6 0x13962a089d688cf 0x9c416b81c51145) (w 0x99407f82b10d82 0x192612582dc8c6b 0x246c56a464d8562 0x128441b465582e6)) (q (w 0xc9c53084a186ea 0x1ff446785530982 0xa3a2a9c0b90162 0x66446b428f8ba2) (w 0x26d232dc06b049a 0xe601c8301065e 0x2e4088801904c1 0x72c23e81d88033)))))) (q (q (q (q (q (w 0xde51180368ccb 0x1b411f805f0139 0x19ce0e587ba8ce3 0x2ba222ec24d08b9) (w 0x1a9435e847b016e 0x13a624084e88ceb 0xc34f80230df5 0x1a0e0e588c08cff)) (q (w 0xaa441e804304e9 0x1204276404388ce 0x212a154c24b0a8e 0x1bba233c68f1526) (w 0x129415446a984e2 0x8dc04c42a98716 0x119c4ce863e894b 0x2bf401b46b58d1e))) (q (q (w 0x1fdc2c489db021e 0xc042ee85e10ed6 0x976259825c806f 0x27aa360c5030e85) (w 0x3bc0e946cf80c2 0x6ca053c0a7023e 0x287c1db40ef803a 0x1b4615982dc8367)) (q (w 0x18ca369c1cb0ea5 0x12642fd85ab1492 0x18ce28c851d0a1a 0xbd61f782f50741) (w 0x1ec20d9c0f30365 0x6ec1d946d58af6 0x1e2c4698b0907e6 0x22ba1d9c4b10fee)))) (q (q (q (w 0x1b5e3c587e70dfe 0x194a053ca0b014d 0x25d417d83f31136 0x20c0e943b7876e) (w 0x57c0b1812b025a 0x1b663db873a8107 0x76e0e5847d03b5 0x243a152c5570549)) (q (w 0x8fc03886dd80b2 0x5fc3f7883103a6 0x1c9e4ed891c8dff 0x200424f81af0895) (w 0x904276444b893e 0x37a240c481094e 0x29744d240df870a 0x14c41b0849f881a))) (q (q (w 0xd8620683bb160e 0x32253c24905b9 0x92c454833d070a 0x1d4e262863b08fa) (w 0xea422c88b70019 0x6860d08a2e8753 0x74a1d4c3bb0751 0x10c2030c57b00c2)) (q (w 0x740d34431815a 0x1cc03e800c8ecb 0x3203ec0990136 0x1f404cc38d070e) (w 0x141c532800c80fb 0x20400643878a76 0x143c12b827e871b 0x16dc2c88557024e))))) (q (q (q (q (w 0x24cc4f041278462 0x17c0e942578526 0x50436e85a104ff 0x92416b84490286) (w 0xc40d34143832e 0x48407280608063 0x1c411f809c8893 0x3f4023450782fe)) (q (w 0x11e18681cd00b2 0x882026c3030099 0x16c163807f046a 0x64448540fd899e) (w 0x73602c827e8323 0x74a0d9c3bf0365 0x16402f81450256 0x9344d083ef00e6))) (q (q (w 0x1a8c4ee869c80b3 0x14f436842218d36 0x14840a68360858f 0x5362aa853b0752) (w 0x642186c53f1495 0x3240e94191818e 0x26841c6809a8193 0x18c126836182fe)) (q (w 0xd841c4800c871b 0x45a1dfc24d1342 0x3fc52d44cf80c2 0xf5c2af4521847a) (w 0x1c415f808287af 0x1e02041c1b700d6 0x1714570455582fa 0x5fc1df45578bce)))) (q (q (q (w 0x45434780490d37 0x12ec3d6469d93be 0x26a21b7c3fd06de 0x9542f080e30b12) (w 0x38e42282d111da 0xdb41c0838d0d1d 0xdbc2c180e284ab 0x53c45640e38e56)) (q (w 0x179c2c7837a829f 0x3b4537811e86f7 0x255c43a869c871b 0x3b40be803c87fb) (w 0xe8c3528863018e 0xdbc05c89fe807b 0x5dc14d81090202 0xfcc1a987d28977))) (q (q (w 0x115a1a9c0ff007a 0x1564220846f08c2 0x17ec24787f70b12 0x2e405885dd0bc2) (w 0x28fc1b7884f03da 0x142c14982bb01c6 0x9d40db84bb02ee 0x3fc1a983b905f6)) (q (w 0x1d2c01e84bb0dde 0x135c38787510746 0x1c05581d2807b 0x3b4078835f0832) (w 0xe8c3528863018e 0x1f4c05c89ce8157 0x5dc14d81090202 0xdb446887ac81c7)))))))))) (q (q (q (q (q (q (w 0x12a419e84ed095e 0x3c607f83f30c6e 0x1f8c18d8445063d 0xa4c51f884f0bc2) (w 0x17c347838111ca 0x74c0da86650092 0x3c41dc898505f6 0x9e428182410e86)) (q (w 0x1bbc0e587ef01fe 0x11f4055817701c6 0x142c3878751007a 0x74516403d836e) (w 0x209c4ab82950456 0x171451f82d5122a 0x2ae12885e70ba2 0x180c3ec85930ab9))) (q (q (w 0x34400e81bd0eda 0x1f3c2f988450bba 0x38e12882d10db6 0xa6c3b68ad30dad) (w 0x3fe47882d081e3 0xd7403e806b03a5 0x3203ec1cd0332 0x2a5c03e809d00e6)) (q (w 0x3203ec1cd0332 0x60c208853b09aa 0x7364fa86ee8213 0xe2c006863b07d9) (w 0x1c8a13ac4e706f2 0x8d453842bb92ce 0xcf62588524846b 0x1d2a00fc01f0385)))) (q (q (q (w 0xd4e0dd81cb1132 0x22ca1afc5030e45 0x7fc577436f836e 0x16143f487730eda) (w 0x2c448e81130b0e 0x142c2e5860315d2 0x16821bcc5fb04a2 0x60456c806b00be)) (q (w 0x17540a243b9836e 0x604061812b0ada 0x60431a43ed836e 0x1a3c5498af68823) (w 0xe3c03984a48833 0x9821c7c1b70302 0x7e0e1801f0172 0x98602482df1525))) (q (q (w 0x32c00285bf0761 0x228a002c3bb086e 0x32c10b86c303a2 0x10dc3848b071306) (w 0x7460db819b0776 0x222210bc1b704b1 0x140c4f842598aca 0x5ac16fc7570e46)) (q (w 0xec635286bd0e76 0xbfc51084bf0c0d 0x143c24d87f70ca2 0x187c31284ef0a1a) (w 0x211c4a98825106e 0x1116387875106fe 0x115e05b816b04b1 0x1bcc035805f1149))))) (q (q (q (q (w 0x9240c0808102c6 0x10462908410894b 0x1e3436444a98dde 0x74a25dc607140e) (w 0xfb61dc86f307da 0x16a40ba82870d1d 0x1d5c1d8851f0a92 0xa1e0db86a50e76)) (q (w 0x108415c80f70285 0x1d6c16f81750d1e 0x1cec1d886a5050e 0x62c54940f7836e) (w 0x108415c812302be 0x16342cc81150276 0x16f43ad85c3019e 0x2dc0b5849d0f2a))) (q (q (w 0x1cec30e82510d7a 0x200c4ab41438d4a 0x2a4c1c0887c850f 0x1e41f642df8d1e) (w 0x1294006899507ce 0xfb21d8c1810c6e 0xfb2252c3ef071e 0xa1a1f3c00d07ce)) (q (w 0x25dc3ad83ed8a16 0x12941d844bf81ee 0xf9e25283e68763 0x208c412837511f9) (w 0x142c12887fd0ab2 0x131c02383e689cf 0x139c3a588050d1e 0x25dc3ad870f0ea2)))) (q (q (q (w 0x1c447485da808f 0xec415a87990c2a 0x11c0ba868f094a 0x2b405c80b10e46) (w 0x92c39d86a5097e 0x6dc0a1818101ee 0xb42023c1430952 0x34402884c114c2)) (q (w 0x266c2ab81150a2a 0x163c2f3837f02ee 0x28fa07bc8490c56 0x2ac443488bb034e) (w 0x18ac2f380f70172 0x5dc38787511092 0x1a9439d87030eae 0x52431040f7808e))) (q (q (w 0x1cec3ab81439092 0x154431442b58e06 0x3dc37782b50eb6 0x298207bc6a5008e) (w 0x107c05a878f03e6 0x35406885df0b0e 0x19d421d8565050e 0x1c0c0bb870f0ea2)) (q (w 0x35635286bd016e 0x28c09d85991029 0x14438783a30bf2 0xda44f48115005e) (w 0x35438180b702ee 0x1cec35280470d7a 0x28e0bb8608805f 0x15942c388730d39)))))) (q (q (q (q (q (w 0x10ac1a3842e81ab 0x163c3b985e50c56 0x23a209dc5870b1a 0x17c00686f30106) (w 0x21cc0bf836100b2 0x1a3c1f9836d049a 0x17e4e5842b085e 0x11d43a5417f82ee)) (q (w 0xa4c14c87d90842 0x1dcc4dd8a3f0d92 0x18ac31085e70ba2 0x2b405c80b102fe) (w 0x1d44051875b01aa 0x1cec38181770e1e 0xf206ac72304a2 0x208c41283f706ea))) (q (q (w 0x5dc28f854d0a16 0x149a01ec73b0e06 0x10bc1f9836d0a0e 0x45431080490856) (w 0x5dc09d82df0aca 0x241a0bfc1b70e1e 0x28fc16a86c911c2 0x18ac31085e70ee6)) (q (w 0x1d6c0bb875100be 0x1c0c01e817f015a 0x1c8c06a86ef0e76 0x1a9402380f7005e) (w 0x20424b8236805f 0xf60db82ab0126 0x2dc2e289570399 0x124c28e866f0d4a)))) (q (q (q (w 0x140c3a1802f0eae 0x1d2a023c7230d7a 0x28f400389e501f2 0xfcc205840506a6) (w 0xfac1dd875703a2 0xce4002405f8f16 0x103c51a83a105d2 0x17c37783ed015a)) (q (w 0x1d0c56386670cc6 0xeec0cd87570a06 0x16023802f07d6 0x143ad840d0619) (w 0x1c8c023802f0776 0x14fc3d940058e06 0x24e0db81ea80bf 0x217a06ac1b70f31))) (q (q (w 0x6dc45140f7836e 0x5fe0db88dc81f3 0x12b20e8c1b70489 0x6dc15e41eb836e) (w 0x8de0db886083e7 0xa22122c1b704f1 0x6dc4184279836e 0xaae0db82be8513)) (q (w 0x90a15ac1b71295 0x6dc2ea4243836e 0xafe0db835a857b 0x11211cc1b70471) (w 0x6dc0214045836e 0x6de0db86fe8087 0x142c3ad814d0e45 0xbc35e80b7050e))))) (q (w 0x1c8a16fc6a5000a 0x151c16f819b0752 0x163818005005e 0x14377861b0e05) (w 0xb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11438305440071300866067),(1,2040039),(2,1117010915288940597),(3,8043753310768690602117),(4,954848892909838389),(5,9445881510103208362199),(6,14631420108),(7,74961592161353975825744004),(8,77379554481080116186423441),(9,8855410050008354005104),(10,1121521665903853751),(11,1026944425064693846),(12,93097618525725993520513029),(13,59489890207579535826670932935758250000),(15,802278236434727870831383691289),(16,7674638256168252850309),(17,16711688345),(18,3210012722242485690388),(19,8117414157133615939717),(23,1117015867319844917),(24,7707595455875445837316354109382660),(25,11843201538727830822919),(27,3579411178944602461910749783835486297765609478),(28,46524744597915008057069829775958392850),(29,136903426236569),(30,7859182267445667872913),(31,6494006103054195196039),(32,4538408008819061309486),(33,70126220897294128854261932),(34,9408924972111030304961),(35,9150666042678476734517),(37,16712073328),(38,12101573076291801980935),(42,479170744036687511012086748975743252226080),(43,118757524643975),(44,72845639868082703123513489),(45,15503581351),(46,34730239759267013683386250625968807989),(47,140202833854657),(48,10268852361),(49,10268844169),(52,1878056575118319633),(59,1216014784571498502),(61,71938096854073946101915783),(62,74961702832821664457310353),(65,77077212075463599038013581),(66,8301967182757513920662),(67,131401304367238),(69,1441196415341699081),(70,12953460911),(73,12483674284),(75,4501491972985013379097),(76,123709689569425),(80,1365185175439756402694),(81,572010483352526873),(82,15827698258648691277843),(83,7969952807179208827016),(85,589387837002696343609325828258289911332889),(87,3468379716619109343251),(90,1002816059063645395572853194758),(98,1022615853110482847218524635158),(100,959350843269857414),(102,311992929976338370547801489474),(106,12953575596),(111,633898146196781233204186701977),(112,51509329287318229683920247373133037572),(113,1182079706812448205713430045888460563857768473),(115,136903627317395),(116,1117009815845134485),(119,1315106069726666773),(120,68625776815223275156389486424987459637),(123,140750441808029),(124,106115557081245),(125,31133049881308641494245398),(126,140203236122769),(127,4686022485558174400544),(128,4685765758938131988502),(132,77077913344508114606178461),(140,1860043276791988246),(147,4649857838008112019977482227379875843659677712),(148,1000349549894503898937069010997),(151,42374172997506639345862977524197367940),(155,1753174),(157,1265564826034774048),(161,572019281593114649),(163,34156213151735781605679149),(164,3416191),(166,1148550411231879381),(167,67405584405334354543452296),(170,67404108418090684514402440),(173,932349587209011350),(191,1153061707238981804),(199,9445746394417134674113),(200,66498779315121293119135889),(201,549492486222094361),(206,72846082459332233862955144),(208,9445746381770603233425),(209,762601289780493551067883257862),(210,93702598165046504173256710),(211,262473513872351470606270898180),(212,8486470664936548933766),(217,8486470664937018941593),(218,11611185285),(219,67103242125832373004279940),(220,16711385116),(224,32038674285319895036256262),(225,1459221259950268420),(226,12282355879),(227,4685981958661636489293),(228,12282290311),(229,15503646887),(230,1117016417076158518),(231,34156213174242234870399008),(232,1148550411634352305),(233,9798992004),(234,1035927981531652230),(235,127555161342116),(236,1044931881714614408),(237,1085494516071661704),(238,127555161325704),(240,70126220897272134661693519),(241,311995045965322454789477810225),(243,105565801119797),(244,103915594154037),(245,1153061707239137437),(249,1148548761762848940),(250,7464689339364227666481515552194605),(252,38387896201690914952224790),(253,1387138925357047853),(254,8302034751047588880529),(255,14020912671778255814701),(256,119687567288493311217205314),(257,1148554810285105371),(259,13577312602188096593959),(260,435612607086797223265232412330160432611348),(263,20937612818534210665086773302172762120),(264,84628017354219986402648089),(265,13208337187766832455727),(266,274853519207739438184538759212),(267,1085491218207924381),(268,77380439947316950245572761),(269,1720444884026613847),(270,4685981958111478136912),(271,131957436235919),(272,8855464099251128369176),(281,12618689956779578343446),(282,788217905451991176),(283,67102135280663800793243798),(284,136905372475549),(285,8892267488468502978696),(286,12953460909),(287,11879686289),(288,16174686381),(289,8191223660772439761038),(290,100616858026134),(291,72845455256526777952116878),(292,12953460881),(293,16174817457),(294,16174686353),(298,74962293128621577533661265),(299,68626588210672242716571518999592427575),(300,508960087763845140),(301,557139515682824358071186325557),(302,13577312604388730921039),(304,74962293070094573854990345),(305,1387137824704405529),(308,7748194942241286616875219410231340),(311,2089328375840462830992616904319001),(314,9408924968811891458263),(316,631422266376491898638158921885),(318,9408663684156731105303),(319,80274080735366),(320,72544035543912610829885504),(321,544751652071309446774061629493),(323,67073900716052),(324,8191178622027387027601),(325,864795044787617845),(326,572010485298470929),(327,130875665854789306477371414),(328,972895729965277332),(338,38085074315869460088864812),(340,1085493419378843841),(341,17114325164),(342,136899667460124),(343,58488323989294119036182413722093928452),(346,1153061707239055532),(347,262474421489161483201370275844),(349,140204377301145),(350,7121294479103190245517),(351,140754602877100),(353,13208364209916567396390),(355,9408924951217222058144),(357,14942159957622517809158),(361,34156213156237182209867793),(368,99143871166988698312605766),(369,7221384604042931439805398318759940),(370,8376949636931804880066890956980228),(371,4685981958109330333749),(373,136904298946775),(377,13503584176538181550126),(378,8449581680390233628820),(380,572019281996062817),(383,1612350795918622799),(386,13208377720165559361615),(387,3837386685925652897799),(388,1955580067739177500680),(391,1072088114281993257530501275686),(392,131957302001836),(393,4685981961960238669925),(395,9408771827179080302737),(396,15089733919008555704326),(401,1576329145255452749),(402,77077876446516366821392574),(403,15053020595190753755202),(405,508963389520125997),(406,11806488217657465561117),(407,1261037034399776773),(408,56826646987983072070371289755791048708),(410,14021110830164813267021),(411,1932106369327538188),(414,314473646385435442613838282814),(416,1720444883154165807),(421,2292184664666116057847432250703894),(423,1860056472676393039),(426,572019281996030039),(427,1008892088639037473),(428,9445746396616225054880),(430,7637744768020833730696),(431,2031845),(433,436893148682518557),(434,1585320400987480096),(435,15385134050510213914643),(436,18858024980),(439,140753663172765),(441,292766415063351318),(444,172881056715527112327458042139329480097817),(445,130872972229247861686247449),(446,454916893846011921),(451,1148550411231789246),(454,7969961797884177514512),(455,72845898122517876999069831),(469,1540298698364862486),(471,61146779990770191806619569453269368848),(473,8377170021391626157596037717229671),(474,122060287959223),(475,41376602901658493032145805962541572158),(476,8117526765266241986693),(479,8892312516218238148744),(491,14500127188533453094978),(492,15089724909611687182352),(493,210015244632158),(494,15237560095721782919194),(495,436900846472011805),(497,1117016417478811854),(498,9408924968811823866001),(500,1013427027905290373),(504,77379554463063518116839580),(510,41210956469836181977760320908328902676),(515,229255422582804),(520,118210453495965),(521,136354543165644),(523,238708374114566152),(524,614061784652414411177441099801),(526,7822122110923905179665),(530,3578961113414168117256),(536,720660063086321685),(538,144295842228694529811631131977382908624920),(540,1148554810352066750),(541,3578961118363849564180),(546,9150094024499348119584),(547,140754602909879),(548,972865490711142548),(549,4501473983878291431469),(550,1008889889078911009),(553,13208440776058034995287),(555,508960087763820569),(556,9445746396066469290144),(557,1013429777154580625),(558,8892253969422276984968),(559,508962287592382481),(560,1261029338288168967),(562,16711843942),(563,99141067442040627991724057),(564,8855509139100794405047),(570,9408879932265995960510),(571,15638257893),(572,1117009815845118086),(573,1116978479695929377),(574,16175145191),(575,1261037034668236817),(576,1153054011127627949),(577,16712081641),(578,1013427027301343385),(582,1000349247404609903721661693974),(583,277331515718263861816842534956),(586,940931147243236946980230406176),(587,121510330744989),(590,571986293089869849),(591,9408875429215721939150),(592,53331481698336),(593,945896811412547764048678862926),(595,1153027620230922385),(597,1612345298226176038),(602,279805884750272094817453727776),(603,272378244514564324466885181462),(604,945897415875457571913424764975),(605,172882219891467662214977895839617413136428),(606,4686022490505305563183),(608,1823994134176776196),(609,1769950938648330244),(615,720660063086346386),(617,1080995317645164718),(618,9445818456959444689053),(620,1022608598670229526448183894038),(623,15237582622516415488022),(626,1121528813937500375),(628,8892402629997059768496),(634,534855084039571235893722669109),(637,1744948),(640,1540282755446136839),(642,136903426236440),(643,936843840786145416),(648,28412966809694823700963348),(649,1720444882952609847),(650,1261038133911388167),(657,1153027620231053345),(660,136349240926345),(681,649855191938840486721997486650709773620359982247164690453),(682,972895727549358216),(683,15975173130948329078804),(684,1787965337157812228),(685,277332120254960645426268094510),(687,14499618272979467206722),(688,1819512527466643500),(689,16711352344),(690,27984830484),(691,486442091438907409),(692,9408839372927153684625),(693,8191286718313780134033),(695,3456759802611396243640586916833859183545827332),(697,3481873),(698,14794766178158820032578),(699,1540282755446136851),(700,3252501),(701,10268778631),(702,67077793390624),(703,9445746394417134698689),(704,1148550411231920273),(709,136905372737689),(710,3514649),(711,3547417),(712,3219739),(714,3984965149811404062756),(715,2629917),(716,3514653),(718,136905372664001),(719,3252517),(721,508962289807368240),(722,3252519),(725,14942340130748496445506),(726,3416172),(727,1783483730447679532),(728,3252549),(729,1842030525603495980),(730,14648255077280829849604),(732,486442092177580112),(734,1955580069388444942356),(736,8117526762517462917254),(738,3547445),(739,2039860),(741,3726481021159518445573),(744,3547447),(745,3318111),(749,136354073264332),(755,3547457),(756,4685968426419056189462),(757,4685909891718998056985),(761,2398355982999265525792),(762,3481929),(765,14610298737421724516418),(766,508963939276038161),(767,1720550988039331887),(768,106115154362503),(770,18112881625602677411431079099828224049),(771,262470492037476332793191841836),(772,69823350890528),(774,71334740884036637108084869),(776,3514711),(781,14429986999),(785,2398292919958219440148),(787,16711680064),(790,9445746397715736666272),(791,3416421),(792,3449189),(793,4237295412964702368001520731295495772617146372),(798,3481959),(799,1441214007527809041),(801,12618036868861837647879),(802,1117012568382750917),(803,423386195876323335),(804,1153054008711561376),(806,1153054008711504032),(808,3481969),(809,13208440776058035019846),(810,122113314269300151912964113),(811,1153061708514443439),(812,9408924951217557602461),(813,8892344039765556920453),(814,17114259609),(815,1148541614803255489),(816,3113067),(824,936843840987472005),(825,140203236188310),(826,74959156884840887391526934),(827,77380144799411771899355281),(828,13245334262553636167702),(831,136896043286552),(833,140203236270263),(845,1085487367500996744),(846,5679688780127777386620003239010324),(852,1116997172333822006),(858,74958713987364174378311705),(864,16644743268),(866,2576128490155799620174094440783916),(867,193522570109007),(868,3113019),(869,8301958157414907936913),(870,616563661100781970225081491660),(871,1013427027099984005),(873,127008022913177),(874,7969682573057946550336),(876,1835104),(877,2398355982999265476630),(878,792721505079361671),(902,1261083213888143380),(904,136349240836228),(911,16711860407),(915,119998505633616957727252489),(917,7181353014),(937,9445881516150925041857),(942,1540287703718486098),(943,2892057),(944,210015244501054),(945,945889557857517472536567668761),(946,262473513872351470606270898197),(948,28412966809682178847457288),(949,3383639),(950,3383607),(951,235299179765780),(952,18740379584583234373206036),(953,3416445),(954,3121505),(956,549492487161618457),(957,9445881489759759892637),(958,140204444410049),(961,4685896380920317272089),(962,28412966733120985182158868),(963,1396149973036736534),(965,3383679),(968,3121521),(970,1387137825643929625),(971,1387154318519672857),(973,972883632652992648),(974,1153027620231053457),(975,3416349),(976,2892061),(977,136350247157824),(978,3121473),(980,4169428084752600719442),(981,3137889),(991,226505905537056),(992,3579091736498885148704),(993,3514721),(994,436900845263912992),(999,2398355981899552555040),(1000,69825297129527),(1002,257515709270439689015296950280),(1004,3456759802610970293228846808983953707041439748),(1005,1148541612990840974),(1006,3023207),(1008,56826646987983072070380302455355416580),(1009,3449161),(1010,38386973832963681350492182),(1012,3416373),(1013,29319919505397767626555414),(1014,86321730322579),(1015,117110270566547),(1018,8301994186211859808392),(1019,3383655),(1020,9445881507353825247385),(1021,26296534932601183815335961),(1022,3800277004653611393031),(1027,571992890495352870),(1028,8195039304452853096163089016373292),(1030,1157562007659987008),(1031,62870636653085369849487502),(1032,69823350947872),(1033,59379198369812),(1034,28723027988),(1036,193520556818509),(1037,122113314206249757130022944),(1038,3837359660480604667912),(1039,31435650401713008331194376),(1040,2891859),(1041,67076719624224),(1042,67076719509536),(1043,169328482099236),(1046,3121495),(1049,3113087),(1050,14499438108649850052614),(1051,59380138115104),(1052,34156176199688194714189870),(1053,436900845264027680),(1055,124825649627337670324174870),(1056,549492485215731741),(1057,762601289780493551067883315206),(1058,2398355981899552522260),(1059,193521630584864),(1060,1585329197751476249),(1062,9445854489604888641688),(1064,549498532529569824),(1065,31435023104301719850500104),(1066,28412966863738020437475350),(1067,28412966809694825110355993),(1068,140203706269879),(1073,119311306506264),(1074,68010268680586249578455185),(1076,62126769414176),(1077,34156213156237183216386080),(1079,140203706269883),(1080,122060489269405),(1081,140202431127709),(1083,32644834507279763107266628),(1087,864776896871931929),(1088,1585320401456832537),(1090,10330415389651463372805),(1091,27984830500),(1093,508942493698654225),(1095,1148554807130701919),(1096,16711843940),(1097,15237402456538739040278),(1099,972895727549358228),(1102,77380144799408472895103136),(1107,436900844458508320),(1109,1540282755445891091),(1112,9445746394416664543327),(1114,68010194893611054184792209),(1119,1612349146651205719),(1121,122105418783589787157012497),(1123,1080981565830127687),(1124,4685981960860726853680),(1125,12101573076290526978065),(1126,13208364209916567281702),(1127,436896997912608790),(1130,140202632265839),(1133,140200686051478),(1135,140203907670241),(1139,1720444884026400827),(1141,140203907596481),(1142,2398355970353002627092),(1145,69825498693664),(1146,238047958835236),(1151,122609976639614),(1152,17114521783),(1153,13577312602189506150448),(1154,508967237811044420),(1156,25502253147),(1158,140754603090095),(1161,1603338648727339085),(1162,11437445232199360462895),(1163,7159948112750666827515162131636233),(1164,136903760986136),(1166,1787965337627672585),(1167,193521630584926),(1168,1585320401456799761),(1169,1585320401457127453),(1170,122113314269304002955452448),(1171,4685981960860727042128),(1172,15101255833),(1173,1860038328989663254),(1174,436899197472735254),(1175,1540298698834763798),(1176,999917329071923353),(1178,8523595838),(1180,1148554810352271576),(1181,1035946675980648582),(1182,436900846740176918),(1183,1148550409084076185),(1184,140754602672223),(1187,1116979029519540358),(1188,140203907473601),(1192,69825498636320),(1193,62128917159968),(1194,15101288605),(1195,169328482099220),(1196,67),(1197,1585320400517308441),(1199,124825649627337670323806215),(1201,1261043631469543441),(1202,886442145340542819275419435078),(1203,140202162692249),(1205,9408924968811622957209),(1207,1153061708313141438),(1212,2398355982999064150038),(1213,210015244501039),(1215,72846082666534654589804701),(1216,9445881507353825247377),(1219,118761685573767),(1221,1261061223655587857),(1222,572010484829003831),(1225,1153061706366836926),(1227,11437553318590417379350),(1228,93696436884977388666396697),(1232,72845344589573134576918664),(1237,1013428675696337044),(1238,972861642218995745),(1243,32039153918684608174850087),(1244,15237433991081979469849),(1245,229251731570733),(1247,4169432588350617026568),(1248,1148550411634352311),(1249,1153061699789250623),(1250,954848886466486293),(1253,193520556580881),(1254,8191210155471317213326),(1256,1153058409375604949),(1258,140754602958911),(1260,2531455),(1262,62129185759264),(1264,1022571721747150195295640870967),(1265,1540287703248683030),(1270,140204377366732),(1271,131951059804241),(1273,140203236507823),(1274,123709488275639),(1277,4685765758938132119574),(1278,2150098845719631841347876782391300),(1281,11437373172956055117849),(1283,1720444884228038718),(1284,1540284404982276118),(1286,15237433991081509568537),(1288,32040297616812779986280454),(1289,11363649242107862032389),(1290,77379554490085665703985309),(1291,118209782267967),(1292,15237582618667923464254),(1293,8080633258976881049740),(1296,279808000370424893023302664236),(1299,1585336895406874711),(1301,84931097580054907558871062),(1304,169328750534692),(1305,14093884496543895789647),(1308,15089828501747556081668),(1309,25502253115),(1310,1720444884228038750),(1311,1441205211435089945),(1312,122105677222655503525879852),(1313,3113051),(1314,14905541226988472623148),(1316,14647106643980540108804),(1318,1148550411634614455),(1319,208915397386285),(1320,1657456611449176161),(1324,1387164214124453908),(1328,14905446628856175190060),(1330,140754602909886),(1332,69288159438559510881229184845151092782),(1337,1148541614937350327),(1340,1080990367291875392),(1345,32038895686787773938122796),(1346,508962289740161053),(1347,136351724003460),(1348,436899197473046560),(1350,9372026980913873535142),(1351,77077544251975361669415054),(1353,136349105725449),(1354,136349710737540),(1355,1117016417277452433),(1357,1116971878934913049),(1362,1013431426018943123),(1364,1148554259522642124),(1368,508962289740161049),(1369,16711598134),(1370,1116971876787429401),(1371,136902083379264),(1372,9150670551779823460556),(1375,16711606296),(1379,136355549839465),(1380,136354877808745),(1383,77380403053827703516528797),(1390,169328750534676),(1391,1116978473051824149),(1394,1540300897656692758),(1395,154485075124244),(1396,2029380556482165260308),(1397,3579060193707361017881),(1398,3209981195944173182996),(1400,1540287703248429078),(1401,8486204919017993150497),(1402,193520556679200),(1404,123314344747334449559617602),(1405,1365185175439622160390),(1408,702640713217089569),(1414,762605220375885837396548403206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2683657,get4 s2683657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2683657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x320cdc5470341 0x152c20681fd12aa 0x1a3c0cc8011116a 0x147433785e70c7e) (w 0xfac28187430926 0x1d5c02387230776 0x1a9400282c9005e 0xbc30481cc8023)) (q (w 0x1d6a023c00508f6 0xbc023814d829a 0x1822023c0110e46 0x1bbc4ab8997020e) (w 0x19bc2e885c513ea 0xfac13a875b1066 0x14352802f0776 0x1600880470e46))) (q (q (w 0xa44008c0c100c1 0xe8c43180ed0f36 0x1c0c3918005020a 0xe8c4318722805f) (w 0xcb2023c005020a 0x1efa083c0f10bba 0x11c08386ef0766 0xdfc0b8800501da)) (q (w 0x120d0cac90e96 0x1cec0d0875b0576 0x68601786bd0eae 0x1d6a0e6c1710c11) (w 0x1af400281cd0576 0x7f639d81cd805e 0x140fe86d30ddd 0x1d6a0d0c1a103fb)))) (q (q (q (w 0x24a4002427592ce 0x7520d0c1a10523 0x7560eb81dd0af6 0x94405980bb01c1) (w 0x6fc2e885c512ae 0xa6c41988070cde 0xe8c0a680e184a2 0x1af400281050e1e)) (q (w 0x37c24f414d8342 0x3843ad840d0a76 0x41438783a3029a 0xf0c01781a10d7a) (w 0x143a581cd0e76 0x261c50b8934805f 0xe8c082886307e6 0x1bbc00281a91262))) (q (q (w 0x1c8c0028275005e 0xb62017c29103fa 0x2fc03040d581aa 0x1b1a05fc11f0236) (w 0x225a06fca330f56 0x1c8c0178005018e 0xcec0074005808e 0x141c1ae839300ba)) (q (w 0x3e4a3823f0106 0x3dc0c0823d01a9 0x1b1425e84ba805f 0x64c35784110dc2) (w 0x87406f849b07ee 0xdfc28581c7124e 0x1c1c38e872108e2 0x11e34b871b0dea))))) (q (q (q (q (w 0x17600283bd0006 0x1c84041c1430d2d 0x1c5c00283bd00ba 0x1c9400283c1077a) (w 0x7aa02ec005077a 0x1abc06ac6f5101a 0x9640b5817711fe 0xef402e87210a3e)) (q (w 0x277444840e1800a 0x5dc47f80d48287 0x3844e287210286 0x17428f8005077a) (w 0x1c5c00283a31232 0x17600283c1077a 0x35600184ff0e35 0xc27f80470e49))) (q (q (w 0xcf2023c0050592 0x1cac3aa86fd0536 0x12070c4870916 0xbe437c414d89fe) (w 0x68427f80828343 0x1d1455887048107 0x35427e804b0106 0x26da023c047000a)) (q (w 0x3c4161865311ce 0x187c11387f70f16 0x12c40a3842f10d6 0x11c0a686968107) (w 0x11c3be8004808f 0x11c4239873e808f 0x1bd40bb814281e3 0x12c002804709fe)))) (q (q (q (w 0x1d941684047800a 0x18842f38565110e 0x50e434842f0c56 0x11e00280470ac5) (w 0xbec06786790ca5 0x12c414d84f5076e 0xbfc020851c828f 0x172431c866f122a)) (q (w 0xa1c2b285c509de 0xc4a0d0c25112ae 0x1c1437d81a98962 0x1b320dfc0f10df2) (w 0xe8c00b857f031e 0xc4c2a282eb0006 0x1c9400180f10962 0x5e00184fd0e36))) (q (q (w 0x28f41f983b50dc1 0x20cc17386630f16 0x13f40df871b0e4a 0x1740018717002e) (w 0x1c840a68005008e 0x14dc0054017829a 0x5c0018717031f 0x11c02e8005029a)) (q (w 0x6cc0a78930802f 0x41c169838c808f 0x26b202ec4b10536 0x174373808301da) (w 0xe8c23280e10dea 0x18427e8023078a 0x1c9401d837f01ce 0x142427f846b0e42)))))) (q (q (q (q (q (w 0x5c01183c50a9e 0x51c372405d800a 0x39c03083c5008e 0x1ccc39c80030e6a) (w 0x8c37b873d09fa 0x1400b805d0e2e 0x61420e8688808f 0x1c640768555023e)) (q (w 0xee01d86e080bb 0x18427e805d0de9 0x1c841e2802301ce 0x5c002804712ce) (w 0x198c07983b2808f 0x6a417388330dce 0x3c40df871b0e4a 0x13f401180030e42))) (q (q (w 0x11c0c784ff078a 0x5c00283c50006 0x11e173871a802f 0x1aba02ec20d0549) (w 0x1c9448c8251093a 0x92c2ce854301ee 0x5c1d184ff0dea 0x186c3704083800a)) (q (w 0x14041862709fe 0x13fc3be86f48107 0x181a041c0050106 0xa5c14e837507ee) (w 0x37c41288230896 0x1104237850b1022 0x1cac23287070e32 0x13fc39281770146)))) (q (q (q (w 0x1c5a051c4fd0746 0x28c27f848309ca 0x20c00b80050ac6 0x211406889fc8147) (w 0x290a068c25115d2 0x28fc07185df0ee6 0x2dc05884c114c2 0x1c7438c85cb01a2)) (q (w 0x3460bb82510ffa 0x1b8406881ed057d 0x13f438d890112b2 0x28c27f85350006) (w 0x20e00280170106 0x14d400183c10015 0x28c04184ff0e2e 0x142b18005002e))) (q (q (w 0x24ec004811c8017 0x18427f80ed0aaa 0x2c00180e7078a 0x4ac3654005800a) (w 0x2603e85db0186 0x118c0f284d10085 0x2e23b81cb151a 0x5e0e582b104e5)) (q (w 0x1a3c54981670219 0x20e09680928087 0x2e44ab8add0545 0x17644bd87610fc2) (w 0xe0c18d40a38aea 0xe448e846102f6 0x40d28795003e 0x36450182a104da))))) (q (q (q (q (w 0x1c0c00586ef04a2 0x17142c785d10e96 0x169433487e30cde 0x15d42cd85fb0b62) (w 0x198c1a787510e1e 0x1439787570eb6 0xe94088400b8e86 0x14c02684670632)) (q (w 0x14397870f0112 0x19a43f1866f0b1e 0xde404b817a803f 0x28c00f80170dde) (w 0x1dac33785c50e06 0x19b43e18a270f16 0x1c3c2ba859b064e 0x1464331834f0ea2))) (q (q (w 0x1cbc352875b0a16 0x1d5c2498473000a 0x289c352874b0016 0x142c28c866d0f86) (w 0x1439787570eb6 0x1bbc41a82868017 0x13c11780170b6e 0x2324465832103e2)) (q (w 0x11cc17783370972 0x2c24c83770d82 0x1a943a587030e1e 0x19a43f186630f16) (w 0x1464336866b0ca2 0x1c8c3ab875b0a16 0x4940d682628017 0x2a0c2eb85910986)))) (q (q (q (w 0x9ec06c80d70546 0x2b94455876112f6 0x17143b5878b07ba 0x1d44387866f0cc6) (w 0x1cbc1cb83ff0a16 0x142c3528519000a 0x1aa2005c00b0eb6 0x33c06c81bb0526)) (q (w 0x1e2c41f88cd140e 0x142c28c86630fee 0xc042278ac90962 0x2c35280050e5e) (w 0x262005c7570eb6 0xdec35e8a1510e2 0x1bbc164854b0396 0x63439185d11332))) (q (q (w 0x19b43e188490e76 0x19bc2f3863f0d1e 0x1d6c002872f1066 0x29643a140178eae) (w 0x16ac40485030172 0x1d8419982970fc2 0x1c3c00b83f30826 0x1e2c3b585c50ea2)) (q (w 0x1cec331834f0e46 0x19bc33687c31092 0x1439787571066 0x140c23440178eb6) (w 0x86c1d384af05f6 0x1c8c00b83ff072e 0x1bbc331878b0ed6 0x20cc33785d11332))))))) (q (q (q (q (q (q (w 0x5e002872f0eb6 0x233427b81f50381 0x12c422988e712be 0x1d4400b8ac90e96) (w 0x19443fb85c50eae 0x198c3c585ff0cd6 0x19bc2e889990bce 0x2c3ad86a51066)) (q (w 0xcc2005c0050e5e 0x1fa42c686110032 0xeba00bc5c90b9e 0x14cc18a8207095e) (w 0x143c1d5826d0222 0x17242c3860b0c9e 0x2ba42b2828702ea 0x7e1bf80d904a2))) (q (q (w 0x13340a5833f0bb5 0xe844f9853301f2 0xe60c088730572 0xe424b84cd0a65) (w 0x1d5c22b86bd015a 0xae400f82b907e6 0x1d5c397875107e6 0x7e37780050e06)) (q (w 0x26e450686c900b9 0x188430f87731376 0xf541bf801f0852 0x147c3ab87510e76) (w 0x1bbc128874b0016 0x7e002872f0d4a 0x1594143860b125d 0x18c4171403981b2)))) (q (q (q (w 0x147433186690ed6 0x2e428187430926 0x7c02f83f30072 0x1c0c00587570ea2) (w 0x1cbc35286ef01b2 0x1d2a00fc723000a 0x19ca01cc00b0d06 0xe400f404d819e)) (q (w 0x18441d5401f8e06 0xe606c82870ede 0xc7c24c85ad0be1 0xe418c810b064e) (w 0xc043a8870f088a 0x11c4002872f060e 0x1cbc1fa83f906fe 0x5040f4405d800a))) (q (q (w 0x40c16d84670dba 0x58404685ef0152 0x87c269883f0fb6 0x197c4b78993095e) (w 0xc0422787a30572 0x1bbc06c875708e2 0x14397801f0d4a 0x1c0c005873b0a7e)) (q (w 0xe41f58ade80bf 0x14397830100be 0x1bbc02e873b07e6 0xe63528757003e) (w 0x255c0588b0d0a39 0x184c30585c50ee6 0x94438780390466 0x14397830701b2))))) (q (q (q (q (w 0x7c23886a50dde 0x111201cc7230eae 0x8202ec47102d6 0xca40408243064a) (w 0x604159812f000e 0x5d440e405f90e6 0x113c02f868f1526 0x1d5c1bf84710602)) (q (w 0x14397873b07e6 0x1dac30f891e8113 0x28e3ab873b0466 0x2a634781750831) (w 0x1cc0e9803f04ed 0x108c4f6803d000e 0x21cc051805f019e 0xf54227800b0fde))) (q (q (w 0x11c439d80a9032e 0x1439783010eae 0x17435e80890d4a 0x1a94002873b07aa) (w 0x1c0a01ec00b0eae 0x2c00f803d14e6 0xf420a80390e06 0x1c0c0058039003e)) (q (w 0xc643c2401f8e46 0xe632388cf064e 0x1c8c3ab8ab10d81 0x43a01ec6a5003e) (w 0xc64212403f86d2 0xfe41008327123a 0x17618081771512 0xdc43b9890914d1)))) (q (q (q (w 0xc0c08988530b0e 0x29842d784c1123a 0x1b042498595035e 0x2e41b987510e1e) (w 0xa6412885bd0162 0x1439780d90db6 0xcc40d405f8dde 0xce30b85d3106a)) (q (w 0xc8c360847300bd 0x94406c85bd0066 0x1d44002872f0dde 0x1db40d240338e1e) (w 0x13042d3881b0bba 0x2e405880330c8e 0x9443a8870f0b7a 0x1439786ef01b2))) (q (q (w 0xc441ce834280bf 0x140c004823f04b6 0x2641f585db00e6 0xa2c0fb880e8013) (w 0x21bc1b5830b0b82 0x219400484cd0102 0x17c0b9868f0132 0x10543a5851f0eae)) (q (w 0x21cc39d83eb0306 0xf400586750592 0x7c37786a501b2 0x206a02fc0050e5e) (w 0x8cc26086130bce 0x16f401980b90162 0x36412887510e1e 0x1bbc002872f060e)))))) (q (q (q (q (q (w 0x278a019c44f1592 0x2261cb8a43105a 0x100c30b88350341 0x22618380d90112) (w 0xcbc41389bb0061 0x163c2e287731406 0x8cc309860b0ba2 0x10dc00483450112)) (q (w 0xcc0b9868f0132 0x36412887510e1e 0xfac3ab844f1592 0x1cbc37782c90306) (w 0x19d4439873b000a 0x17c20a80d90a3e 0x1cbc00f86ef0d4a 0xf439d800b000a))) (q (q (w 0x188c12981e28013 0x1f2019c5bd11da 0x214c0e78a930446 0x1d5c17e837106a2) (w 0x8b403e868e80bf 0x332051c7570446 0x2144277850d0b46 0x2b1c249805f0146)) (q (w 0x1fbc43985030e86 0x1c3c01980b70d7a 0x147c3ab872f0ea2 0x17e132873b000a) (w 0x1334543860d0bb5 0x8fc18881f30512 0x1a3c04c850300fa 0x5cc1f587ef10e6)))) (q (q (q (w 0x2400f86a508f6 0xf439d800b082a 0x13c449585dc80fb 0x124c051885105aa) (w 0x1fbc43985030e86 0xcc02f80b70d7a 0x1d5c397875100fa 0x14352800b0a3e)) (q (w 0x24132803d0e76 0x2c026874b003e 0xa0a019c74b0012 0x264065806b0ce2) (w 0x10541f58873025e 0x18e44b2404d831a 0x13435e80b7080e 0x140c3a184410926))) (q (q (w 0xb2435283010d6a 0x2b24002872f003e 0xb143ab8033089e 0x1cec00584150012) (w 0x13e408c4009807a 0x24391400b8b0a 0x11441b387d88013 0x9b428981ff0032)) (q (w 0xf6c3b9850b04a2 0xefc1eb85d68033 0x44456e80490546 0x56c03d8082803f) (w 0x91c0108a870e22 0x286a019c3890102 0xb5c2ed8a87057a 0xcc24b80590772))))) (q (q (q (q (w 0x1bbc3f7801f015a 0x12bc149824f0032 0xf6c3b08a330d1e 0x60419a89210682) (w 0x17143b9861f0cf6 0x184435e85d10b1e 0x1de4309860b0ed6 0x1d4438783fb0466)) (q (w 0x142c35287030012 0x66002872f0e96 0x1af400fc0b7050d 0xce352875b0a16) (w 0x2b3a01ecae70221 0x1f62026c329070a 0x110423785d10896 0x7e43a18613053e))) (q (q (w 0x2b3c1f982a90466 0x151c3a8870f12fe 0x142c25e82510012 0x1a9405880b9000a) (w 0x104c43885da80bf 0x2a4c01e805f0716 0x151c1f5804d0d4a 0x98401e404d8012)) (q (w 0x1341c88acf00be 0x1d2c352803307d6 0xce00485470eb6 0x2a4c021800b0611) (w 0x2e05b80050e5e 0x24005824f0335 0x85c35e404d8d4a 0x1cec01986ef009a)))) (q (q (q (w 0x1d2c38180090032 0x104c33b40198eb6 0x1602019ca9304c2 0x2bb40b5873b07c6) (w 0x2439780b70016 0x2a6a005c6a5000a 0x2b439d876900b2 0x195c01e896f07e6)) (q (w 0x176c07c82610996 0x1af40c088730cb2 0xc04352824b0016 0x252429e80050e5e) (w 0x146a005c2b90012 0xeac03383f9091e 0x11bc09f8a090466 0x1f543cf87730ed6))) (q (q (w 0x10c1c085870b0a 0xc04387868f1526 0xb1a021c16b0e5e 0x135c021824f0316) (w 0x111c2ed8333000a 0x2dc00489490a7a 0xe2c32f40438d4a 0x2a6a026c94907c6)) (q (w 0xfcc3888769071e 0x125c4758261000e 0xf5402186bd0fde 0x111c2ed804d0e76) (w 0x14f44a4800b0dde 0x1cbc3a583010032 0x1a9400287030012 0x262c3af8920800f)))))))) (q (q (q (q (q (q (q (w 0x21541cb80168017 0x14540ff8a1104da 0x16142dd861f066a 0x113c23e84d90cc6) (w 0xa841fd850b04a2 0x78200bc5eb053e 0x128c1ed81bb08fa 0xb4181867b10ae)) (q (w 0x16d42ac864b0c22 0x16ec0ff85af0b66 0x2e405882e50cc6 0x17ac150829f002e) (w 0x113c26b850b07f6 0x11f413c401784a2 0x14f402281d10ef6 0x2bac35e80170eb6))) (q (q (w 0x243a8870f0dde 0x5e002872f0d4a 0x72c0ed860104fd 0x1fbc005868f049e) (w 0x142c1fd87790d7a 0x1cbc35280090eb6 0x1c0c0038017000a 0x1c0c00480171382)) (q (w 0xe44276400b800e 0xc2404b8a930922 0x5e35282510012 0x1af41f580330079) (w 0x1a943778547002e 0x11f4004824b0a16 0xdbc35e40178012 0x242a386a5016e)))) (q (q (q (w 0x1d4c00b875a8033 0x193400485470032 0x2c39d87a30a8e 0x1e3818009000e) (w 0x1cec3d185470c91 0x1e00387228017 0x5e0c080f905ad 0x5ac4a8827d0eb5)) (q (w 0x9c40e280170d7a 0xac406780090496 0x1a9400380d90dde 0x2c002872f0e06) (w 0x36437782b10012 0x1439786a5000e 0x2bd410040078e06 0x454310891d1102))) (q (q (w 0x3ec06983690aca 0x1cbc3a8870f016e 0x1a940038177000a 0x660bb89508017) (w 0xff406c85530db5 0x1d6c439800904a2 0x5dc1808a890032 0x1c3c3a880050e5e)) (q (w 0x1af435280070e46 0xfa019c74b0016 0x132442c403d82ee 0x21cc17a803f8bb6) (w 0x12434d8a928087 0x1d0c1f98042808b 0xf41078769015a 0xc040bb84d70e1e))))) (q (q (q (q (w 0x1d6c43980450e5e 0x1c00283d50e46 0x2439d800b0d7a 0xccc01f404d8d4a) (w 0x1d4438783f300ba 0x21cc00280090e5e 0x1af435280070e46 0xda434e403f8016)) (q (w 0x1af435281770012 0x10a02fc0070016 0x1a6a021c2f513da 0x11bc05480678a52) (w 0x17c05680430e86 0x13406b80d3007e 0x21cc01986ef0fde 0x1af439180190eb6))) (q (q (w 0x1cec1ea80090016 0x1d2c18086a5000e 0x1252005c0050e5e 0x256c1bd83f50cde) (w 0x18840e5888106ca 0x2bac2b286ef0bbe 0x1a940bb870f016e 0xce00380050e5e)) (q (w 0x1439780190d49 0x4ec089403f800e 0x1cbc38786ef01b2 0x1c3528177000a) (w 0x10c0e584628087 0x11400484c508fa 0x2401f875b10e6 0xcc35e86a50e46)))) (q (q (q (w 0xe9a005c73b0016 0x16143f4876b0f2e 0x11ec05b81150b0e 0x1c002872f0d7a) (w 0x5242c340338d4a 0x120445f8742807f 0xe1c298838b095e 0x14ec15a82c50e96)) (q (w 0x1fdc01f875b11be 0xfcc00580090b0a 0x1af405b8aed0dde 0x1a94002847b0e5e) (w 0x166409f4043800e 0x93404e8065102a 0x1a3c024818d0722 0x24021847f022a))) (q (q (w 0x11ec35e80b70016 0x422021c0070d4a 0x1c8c3ad83eb10e6 0x1cbc37780d90202) (w 0x2c35280050012 0xb040424045800e 0x7b45228810809b 0x21c42ed804d046e)) (q (w 0x1c8c26083270666 0x2c406780d71472 0x1c3c08a8113110a 0x2c0c186a50ea2) (w 0xffc00383f3008a 0xfc002872f0802 0xb1426a8386809b 0x2a1c11b405f8a76)))))) (q (q (q (q (q (w 0x196c1c885070476 0x1d6c02680491526 0x24352804500be 0x2c021818307e6) (w 0x2c40ff8126809b 0x9410587e90ee6 0xa6c4fd85e90b92 0x142c12880d91332)) (q (w 0x1dac578825e80f7 0x4442c385850fd2 0x1fbc438806680fb 0x10da033c0090e46) (w 0x2040db8aa507a6 0x141c40786710a52 0x19c37740838512 0x1cbc3a883ff00f6))) (q (q (w 0x4e41f9800509ae 0x1340b9868f0086 0x21600480070d4a 0x260404bca1507a5) (w 0x2761c881830a76 0x1a3c04e80850eb5 0x1a94002804d02e6 0xfcc00580070012)) (q (w 0x25c21e40438086 0x27455a8044809b 0x7b4134404580be 0x293417e82450eb6) (w 0x13cc3a580330396 0x1e2c3cb87950eba 0x161c2c287e90ed6 0x1e1408a86ef019e)))) (q (q (q (w 0x1af423d80b715da 0x1400484d70e5e 0x10c003800b0d4a 0x2441a480768067) (w 0x1e2c2b983db011e 0x195411485dd0bc6 0x3fc14b829d0ac2 0x164209405f8a16)) (q (w 0x19402f868f00ce 0xfac2b081ed0506 0x20d439184c10ae2 0x105c05680b90162) (w 0x191c07f829d052e 0xb2400487510e1e 0x142c00580330306 0x1a9402187830dde))) (q (q (w 0x17e002872f000e 0x3d454385290cb5 0x1de0c1808280cf 0x268429487ef0e45) (w 0x93403380770826 0x17c0b9868f0722 0x2439787830dde 0x10c00386a5000a)) (q (w 0x17e00580330306 0x17c3ad84150089 0x1c00486a5000a 0x13a2019c0330016) (w 0xf6c2488743095e 0x19bc33e8517149e 0x3fc2608a450aae 0x1af423d80b7015e))))) (q (q (q (q (w 0x13c02187510e1e 0x934005839100a2 0x1a9401980091526 0x1c28580050e5e) (w 0x19c2048288808b 0x1bbc022869b0a0e 0x1c002872f0f06 0x2a4c1c880490086)) (q (w 0x2400586a50066 0xc5c1f183d2808b 0x6342c08981058a 0x2bb43c286ef019e) (w 0x1cbc35e847b016e 0xe440218007000a 0x14ec35280331526 0x2c00480450eb6))) (q (q (w 0x2684554804c800f 0x1d6c29d80070332 0x2a4c1c8824d008a 0x1400580330092) (w 0x10b2003c0090d4a 0x1fa43e185df0116 0x3a409040098b86 0x247a005c1870f36)) (q (w 0x3e2019c8330eea 0xbe07b802f011a 0x1cbc021c3fb0065 0xd2a022c757000a) (w 0x14cc3a184af0926 0x1d2c56483010a06 0x1cbc1f9875706fe 0x7b41ec404d800a)))) (q (q (q (w 0x21bc17980930c96 0x136c48184af0416 0x1a3c33580fd0ca2 0x2b1c24985670a3a) (w 0xfcc3ab837f0e86 0x113c002872f07f2 0x16c547404f8eb6 0x8f40494051811a)) (q (w 0x5440968051002e 0x21c29940518572 0x15ec03180e502c6 0x9a02dc00700c2) (w 0x1af454a805101f2 0xe7c4f9804f022e 0x16c00585030736 0xae40c383f3009a))) (q (q (w 0x1c0c00380450eb6 0x24bc28c400b8e46 0x188430f87730ed6 0x1fb40304027923e) (w 0x1d5c0058026808b 0x156a005c0050e5e 0x2b944bd834d1032 0x137c3e18233075a)) (q (w 0x198c336876b0f16 0x1d6c1fd870f1066 0x92c49f80050e5e 0x1c0c005800709ae) (w 0x9e23c81168017 0x1cbc3ab80430eb5 0x20843d44043800a 0xf3a026c37f0852))))))) (q (q (q (q (q (q (w 0x16c08b879b073e 0x61c00580cf07e6 0x109c00280430572 0x1d0a027c703000e) (w 0x1dcc28e849306be 0xdfc02784290c42 0x10c4347404f8eae 0x1f0c214838104be)) (q (w 0x1464337866d0b8a 0x24fc3ad83fb0a16 0x1cbc128804f0496 0x33c0038187000a) (w 0x10a027c7030016 0x18c013404391b6 0xfec14687230d1e 0x24fc00b875b0d7a))) (q (q (w 0x7240e280430496 0x13c37782b104e2 0x2c0678703030e 0x2e002872f000e) (w 0x2a00bc4970321 0x14397875b131a 0x10e06080c8804f 0x5c4479404f80f2)) (q (w 0x1cbc3ad83fb0016 0x1fbc2674051800a 0x1c8c06380eb02fa 0x1af400380270dde) (w 0x2ec0d3402780a2 0x1594443806905a2 0x188428786070bce 0x209411482250c56)))) (q (q (q (w 0x1d4438783631396 0xfd400586ef02e2 0xe04002872f07f2 0xac17b839280a3) (w 0x19c403681b506ba 0x2a140a1402b847e 0x117202dc17106fe 0x124441b405f80de)) (q (w 0x1b40da836d040a 0x4d404940618ce2 0x58c0af85db00fe 0x4f2033c1850ad6) (w 0xdb4032842f0f42 0x48c0a88021012a 0x15a414280928043 0x18415580670042))) (q (q (w 0x934031818500be 0x4f42cb82d08043 0x57403282930246 0x17e03c86dd02c6) (w 0x24c2ed807508b9 0x57c03f81310266 0x18c0c2856b02c6 0x80448981a280c3)) (q (w 0x15643f4862f08d6 0x177c05d81bb03b2 0x7b427781ab01ba 0x25e4168843b0be6) (w 0xa4c15588410f9e 0x17c0e9809f00c2 0x1d5c1268021152a 0x61403181e700b6))))) (q (q (q (q (w 0x1c3c1f980510d1e 0x9c16480070ea2 0x1bbc12881710272 0x86002872f0016) (w 0x7bc2e2830f0345 0x18ac06d80dd04ce 0x24f441d87c5114e 0x1d4438780211246)) (q (w 0x2c377825102e2 0x1c32e80050e5e 0xf7c3e04021804e 0x187c02a405182e2) (w 0x58c067883f0bba 0x1d2c564821f0602 0x1bbc0be87510e1e 0x1c01086bd0eae))) (q (q (w 0x1cbc1fc83f507e6 0x11d4257800b000a 0x15441f980270a62 0x15600582c9084e) (w 0x1b6c42280350141 0x15414985f30f9e 0x9440108007020a 0x24a01ac00b0dde)) (q (w 0x2a54015806b046a 0x18c0be89cd02c6 0x11d410f402b818e 0x1c8c2a885310056) (w 0x9c01086bd0592 0xae0058007084e 0x1b7404a8157001d 0x3e1558071047e)))) (q (q (q (w 0x5e434780630056 0xb2421383f3006a 0x1af4005817d004e 0x206a01ac0070042) (w 0x14044ab88270596 0x179c2e2876b0aee 0x1c3c216862b0c3e 0xdfc002872f0ea2)) (q (w 0xd400586ef0eae 0x5e4015868e806b 0xb24007800b006a 0x5e4347806302fa) (w 0x9c01086bd006a 0x3e00384270016 0x51414181f702a9 0x5f406383ef002e))) (q (q (w 0x27b4211872300e6 0x5e43478063001e 0x9c1648007006a 0x197401086bd0016) (w 0xb52007c027000e 0x200bc2d11186 0x292405e839913c6 0x1fa44ab8827003a)) (q (w 0x17742ef876d0ed6 0x16ac2bc85a5002e 0x61fc83f50402 0x2bea00ec0630d35) (w 0x255c41385770a02 0x18ac30f85c50ed6 0x743478001085a 0x1c3c4398255086a)))))) (q (q (q (q (q (w 0x9c00381050ea2 0x1cbc00780210d7a 0x1bbc391800b000a 0x7443987228003) (w 0x8435e8027000e 0x40bc868f001e 0x197400340018016 0x1b6a000c001004e)) (q (w 0x26ec5098a611492 0x16ac00b85df0fd2 0xfd4128837d0402 0x10c090400b87f2) (w 0x1e94319400f80ae 0x10c08d401785aa 0xf240cf8a950daa 0x1c381873b0d9e))) (q (q (w 0x22c2010c7230002 0x5b434787d10132 0x1af40c484590c12 0x1c000873b0792) (w 0x1d6c16487230a96 0x5a013c6ef0042 0xa4c42288690176 0xd144c9816d045a)) (q (w 0x1fe454b85db0d1e 0x1d4438784590c5a 0x10540c4875704a2 0x1439787230792) (w 0x5e00380010e76 0x138c2608a3b1481 0x171432780a50cde 0x255c203802d0b86)))) (q (q (q (w 0x2412015c0ad0086 0x46c176815311aa 0xf84091802b0742 0x62421b836d0132) (w 0x6c40d783c9082a 0xae12884930b2a 0x2cc14a856f0429 0x88c4ab82cf09ba)) (q (w 0x179c2e885c50ca2 0x204337866b0136 0xf8c219851d068a 0x6bc0d880630056) (w 0x124c22f85950d1e 0x1d443878743158e 0x1c0c4875704a2 0x1af400b872f0e46))) (q (q (w 0x9c37780050042 0x1c8c28180010e76 0x10fc1ac8644802f 0x84164854b08b2) (w 0x12141f583c9032a 0x1c000873b002e 0x1d0c56385fc804f 0x10dc54b85030d1e)) (q (w 0x6543ab8873082a 0x439d83eb0792 0x5c0108027000e 0x13c08d40178e46) (w 0xf241268063033a 0x116455c40278312 0xf2429d896b113a 0xf8c21b402b8312))))) (q (q (q (q (w 0x67401381590102 0x1a3c1c8824d00c6 0xac3ad860902da 0x5c01086ef0312) (w 0x1c000873b0792 0x286c55c84368043 0xf241f480290826 0x31c24283eb032a)) (q (w 0x2a5402287f4804f 0x31c000873b004e 0x5c01086bd000e 0x4405340178e46) (w 0x1c8c1e481891356 0x1c000873b002e 0x1adc1aa86be8003 0xcc39840078d76))) (q (q (w 0x36407d40118e5a 0x1d340268758802f 0xc002801111e6 0x15f439640218002) (w 0x1cc400883fb0a16 0x441fd80208023 0x181425a4027800a 0xfe428780410932)) (q (w 0x845448825106e 0xc041bf8471150a 0x1d343aa87590e0a 0x40018007004e) (w 0x84406c8a2a8043 0x1a640b580108053 0x13bc48b40118d62 0xae0c98847137e)))) (q (q (q (w 0x2bac180837f08e2 0x1a9c3a687130eb2 0x140088007004e 0x1a9a013c0010006) (w 0x5ac57986a306aa 0x140088007004e 0x7a008c0010006 0x4436c401f8a16)) (q (w 0x9e14087048023 0x1c01381710041 0x8c09b86d912b2 0x400180050022) (w 0x1fdc3f1801a800f 0x1409b40118ed6 0x86575869e8037 0xa428889c30ee1))) (q (q (w 0x882013c0b701b2 0xc0429c802709fa 0x86001802108e2 0x2bac350805b0d29) (w 0x16c33f40218042 0x2ada013c0030e8e 0x16a014c02313ba 0xa41bf88250916)) (q (w 0x8600080210002 0xae4014c88f0099 0x3a013c0270d2a 0x1bd4007c0630796) (w 0x5bc01380230d0e 0x840b2816b02e2 0x86000801b000e 0x4c3a0800b0d19))))))))) (q (q (q (q (q (q (q (w 0x1c040b8874f09fa 0x2bac35183cb0046 0x8c38080510e42 0x1d244638aeb0d46) (w 0x6c4ac80050042 0xaa005c0010006 0x11c4180837f02d6 0x194451084e08027)) (q (w 0x143c24d84990c0a 0x10bc41288370c4a 0x8c36f8171150a 0xfd41fc80130d26) (w 0x1ba41bf8471009a 0x6c00586eb0dda 0x2e000800312b2 0xc34f80b704b1))) (q (q (w 0x194410384548027 0xfe441c8a210fee 0x126c24c861f0c4a 0x10bc02684ef0a1e) (w 0x25644128a89106e 0xdfc009830108e2 0x1a5415980288027 0x4c0b5817115e6)) (q (w 0x245c4ad40138006 0x1e72010c16b103a 0x110401089ef0492 0x1d2438584fd0e82) (w 0x213423585390006 0x231c13285390566 0x8635180030e92 0x35c3108af500b9)))) (q (q (q (w 0x3ec028856501a6 0x1d3c38580210e02 0xc3a48005118e 0x1a8c0b580b70002) (w 0x2c00080070026 0x197400340138036 0xab2005c00b0026 0xae4253401393ba)) (q (w 0x21fc0ba85390d02 0x1aec000801302ca 0xdfc4ee81428027 0x1a4401186ad0d72) (w 0x2c0400786ae8043 0x8c356802102ca 0x1974355400f8d22 0x1aec0098691001e))) (q (q (w 0x1b6400380010016 0x1a5c01186f4800f 0x3e27f80008017 0x18641cb84b30805) (w 0x278c4f0801f075a 0x1bec180807d0e4e 0x1dac01280d914f2 0x4e05b89570b76)) (q (w 0x11c400f82570e49 0x151427f871b0602 0x255c01285bb0026 0x2acc05b84270006) (w 0x924346401392b2 0xa4c0b2816705ba 0x1c04012854515da 0x2dc00080130dda))))) (q (q (q (q (w 0x52009c0070036 0x1438f401f89fa 0x1bd2013c0010043 0x2644c04029801e) (w 0x4a015c5370406 0x3c34b4013804e 0xa400980010046 0x1ca40d086e28027)) (q (w 0x2dc0008003000a 0x2bb4374402392b2 0x2d401b89248053 0x27643ca803f09ee) (w 0x34c2388169016e 0x1bc2016c0fb01ae 0x1a141e3802d0056 0x2bb444586eb0dc2))) (q (q (w 0x44ac8169016e 0x400180230052 0x4c0b480b7000e 0x1cb400b86ec8047) (w 0xc00280230e92 0x5e01380130002 0xe52011c2e70dc1 0x1fe41f8821908b6)) (q (w 0xf3429b8203082a 0x8c34b87250312 0x1c00080d509fe 0x2003c0170026) (w 0x1e00b8007157e 0x1c009c04b0001 0x5e0dc8000800f 0x255c01282570b75)))) (q (q (q (w 0x1e00380168047 0x5e0be8449017d 0x9e330879114a1 0x2e40588643055d) (w 0x2ac57686130c56 0x1f7412e402982ee 0xc7a015c471060a 0x16ec2f789570216)) (q (w 0x2241b884b3107e 0x11c418082e701b2 0xcac1bb81c2805b 0xc418f831d0bda) (w 0x255c413810b0632 0x1dcc2fa8787065e 0x183c2e8858f0b8a 0xc1c1d686130c16))) (q (q (w 0xc6238830101b2 0x233c3f5831915f1 0x94406c85110ffa 0x17425085ae8067) (w 0xdcc05c80b10ab2 0x36457687fd04de 0x181a01ac17704a2 0x1dcc4dd89150d92)) (q (w 0xb842fb85f10ba2 0xfe41fa82010b62 0x19a201bc2510602 0x126428e86630022) (w 0x461bf8959006e 0xa9c11580ef1461 0xb5440d82090426 0x179c2e287f705a2)))))) (q (q (q (q (q (w 0xc0417085f70bde 0x16c42af85d70b56 0xfd44a982010b3e 0xde1bf83fb07f2) (w 0x1224330883f0cc5 0xffc0b9807a807f 0x10606c87830202 0x10e38d83550e2d)) (q (w 0x11637a880d005d 0x1a025c01f0dc1 0x3c00d8043008a 0xa2021c0010006) (w 0x1c1c38b804b006a 0xc38d83010e3a 0x3c02187150002 0x11940004029800a))) (q (q (w 0x5e40084045801e 0x1342388959006e 0x11c401385050dc2 0x1b64021800f0002) (w 0x1140028029026e 0x4a4195848c8023 0x17ec2d582511492 0x5417882ef0dc2)) (q (w 0xdfc01588770b72 0x3c00080050602 0x9c22084930886 0x10c022801108da) (w 0x1409b86d912b2 0x5605680168023 0x1a008c0110025 0x440008545005e)))) (q (q (q (w 0xc2009c00f0dea 0x95c2ee4017805a 0x130400b87fb1036 0x14dc01180b90162) (w 0x109c02383070e4a 0xc0423887070e3a 0x1402580030e36 0x4c008800f0002)) (q (w 0x3142dd40178036 0x124c00a89571026 0x1c9429b84fd0e32 0x65405f82e7019e) (w 0x141434b86e1079a 0x1c00080030e36 0x6c0098011001e 0xec34b4007802e))) (q (q (w 0x3c00387208023 0x1bd41e8859c800f 0x4003810509fe 0xa4c2914013800a) (w 0x18aa00ac02515da 0x2bd41f98825051e 0x24b4193803306ea 0x5e06c8301119e)) (q (w 0x92c00a82391389 0x1b8400080070036 0x142ce83c7003e 0x5600380010a82) (w 0x150400a89d10de9 0x400384830026 0x1d8c00787168027 0x173c2e886110cfa))))) (q (q (q (q (w 0x5600d80131332 0xd40bb892d0065 0x1d343aa873d0602 0x1a6a00fc0d912b2) (w 0x11342c688730e1a 0x255c57685c306ae 0xe2011c0d9020a 0x10e400683331282)) (q (w 0xc3a386b710e6 0x9600d8001000e 0x19bc23785c51085 0x5c0ef8661007e) (w 0x9418087fd0632 0x5dc49686db0526 0x6c06c825112b2 0x8c200bc0b70026))) (q (q (w 0x258c0d184ab037a 0x16142dd863d059a 0x280c44985cd0bba 0x1ff418080d914c2) (w 0x1a6c345402584a2 0xfcc3b4804900a6 0x7b443982ab0a5e 0x20d426085b7004a)) (q (w 0x36412884d70ffa 0x1acc39b80b10172 0x13aa013c301016e 0x16400684c90712) (w 0x5942268873049a 0x5c39a86b3004e 0x7c01180ad016e 0x25640038483020a)))) (q (q (q (w 0x4c00080030036 0xadc4a08032802f 0x10e4532800d0666 0x24b405c80b10526) (w 0x1c940bb803d0db6 0x5c38d871d0e2e 0x3644ac8013000e 0x4001801b002a)) (q (w 0x545598000802b 0x16ec0fd82cc802b 0x944ea88930bba 0x2c441a84c10b6e) (w 0x135c3fe8ae90172 0xc0438e80d904a2 0x13ac264800c802f 0x13541c8824d07ca))) (q (q (w 0x5c0b98689082a 0x3ec02086af0e4a 0x135c007871b0e3a 0x256400980070906) (w 0x36400a80010006 0x1c7c0008ab30036 0x402006c001000a 0x64372401581b2)) (q (w 0x1c0068541002a 0x5600980010036 0x5a439b80410dc9 0x4c26b801502ee) (w 0x6c003800d0a82 0x7c37840158002 0x14d40098003002a 0x1c000800d0a82))))))) (q (q (q (w 0x3600080210036 0x4005c4ff0015 0x2bec4134013801a 0x16ec00ac25104be) (w 0x1f9450c80db01ba 0xc041fd80510536 0x44002800d026e 0x114009800f0e4a)) (q (w 0x24e2009c001001a 0xc34f871b0796 0xa4c29640178906 0x184c25785d104d6) (w 0x1c29a83ad096e 0x1409b83010002 0x190200cc44104a2 0x75445f81ab11ea))) (q (q (w 0x5fc2958241095e 0x120c00281370006 0x1c0008535121a 0xe04004881e8007) (w 0x374344801502f2 0x1abc00c801d01b6 0xc1f9841b00a2 0x4428281370602)) (q (w 0x5c27e871908de 0x2c00780050d2e 0x4003800d0026 0x3c2c586968007) (w 0x1c00080030db2 0xe27d8001801a 0x1c8a000c0010b8d 0x10006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h30 h36 h42 h44 h46 h58 h59 h62 h64 h79 h92 h100 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2683657 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1111 85),Z2399,Z3670⟩,⟨(R u79 Z335 79),(R u85 Z1475 85),Z2686,Z3896⟩,⟨Z558,(R u36 Z1773 36),(R u122 (R u121 Z2976 121) 122),Z4075⟩,⟨(R u79 Z806 79),(R u36 Z2029 36),Z3427,(R u79 Z806 79)⟩⟩,⟨⟨(R u65 Z62 65),Z1180,(R u79 Z2427 79),Z3759⟩,⟨(R u1 Z408 1),Z1571,(R u62 Z2773 62),Z3934⟩,⟨(R Z617 u92 92),(R (R u36 Z1844 36) u44 44),Z3231,(R Z4120 u42 42)⟩,⟨Z823,(R Z2165 u105 105),Z3495,Z823⟩⟩,⟨⟨(R u65 Z128 65),Z1221,(R u57 Z2490 57),Z3792⟩,⟨Z489,(R u79 Z1596 79),Z2830,Z3986⟩,⟨Z705,(R u101 Z1941 101),Z3307,Z4144⟩,⟨(R Z957 u20 20),Z2255,Z3568,(R Z957 u20 20)⟩⟩,⟨⟨Z181,(R (R Z1312 u28 28) u58 58),(R (R Z2641 u113 113) u123 123),Z3868⟩,⟨(R Z534 u15 15),(R u37 (R u1 Z1666 1) 37),(R Z2884 u64 64),(R Z4054 u42 42)⟩,⟨(R u79 Z774 79),(R u101 Z1996 101),Z3327,(R u79 Z774 79)⟩,⟨(R u21 Z1052 21),(R (R Z2325 u105 105) u125 125),Z3616,(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1131 21),(R u79 Z2412 79),Z3716⟩,⟨Z353,Z1540,(R u37 (R u21 Z2716 21) 37),(R Z3907 u42 42)⟩,⟨Z567,Z1808,(R (R Z3103 u92 92) u123 123),(R Z4082 u42 42)⟩,⟨(R u79 Z810 79),Z2047,Z3434,(R u79 Z810 79)⟩⟩,⟨⟨(R u65 Z68 65),Z1196,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3763⟩,⟨(R u65 Z443 65),Z1580,Z2795,(R Z3943 u20 20)⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1889 101),(R (R Z3236 u59 59) u64 64),Z4126⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2193 u44 44) u59 59),Z3506,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨Z141,Z1225,(R Z2562 u58 58),Z3823⟩,⟨Z500,Z1606,Z2840,Z4010⟩,⟨Z721,(R u37 Z1961 37),(R Z3311 u126 126),Z4150⟩,⟨Z970,Z2262,Z3574,Z970⟩⟩,⟨⟨Z262,(R (R Z1363 u28 28) u59 59),(R (R Z2646 u113 113) u123 123),Z3876⟩,⟨(R u79 Z543 79),(R u101 (R u65 Z1692 65) 101),Z2908,Z4058⟩,⟨Z789,(R u101 Z2000 101),Z3337,Z789⟩,⟨(R u85 Z1066 85),Z2366,Z3620,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1143 21),Z2416,Z3722⟩,⟨Z379,(R Z1552 u126 126),Z2753,Z3918⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1814 u100 100),(R u57 Z3117 57),(R Z4098 u60 60)⟩,⟨Z814,Z2057,Z3443,Z814⟩⟩,⟨⟨(R u1 Z91 1),(R Z1205 u20 20),Z2468,Z3778⟩,⟨Z462,(R u79 Z1585 79),Z2811,Z3951⟩,⟨(R u79 Z656 79),(R u101 (R Z1904 u69 69) 101),(R Z3261 u125 125),Z4132⟩,⟨Z903,(R (R Z2217 u105 105) u123 123),Z3522,Z903⟩⟩,⟨⟨(R u36 Z156 36),(R u57 Z1239 57),Z2607,Z3829⟩,⟨Z515,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2851,(R (R Z4023 u20 20) u42 42)⟩,⟨(R u79 Z761 79),(R u37 Z1972 37),(R Z3316 u126 126),(R Z4156 u60 60)⟩,⟨Z980,(R Z2271 u100 100),Z3579,Z980⟩⟩,⟨⟨Z287,(R (R Z1388 u89 89) u92 92),(R u36 Z2653 36),Z3880⟩,⟨Z547,(R u36 Z1728 36),(R u57 Z2924 57),Z4064⟩,⟨Z793,(R u36 Z2017 36),Z3384,Z793⟩,⟨(R u21 Z1079 21),(R Z2380 u126 126),Z3653,(R u21 Z1079 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1168 85),(R u79 Z2421 79),Z3753⟩,⟨Z403,Z1558,(R u62 Z2767 62),Z3930⟩,⟨Z613,(R (R u36 Z1839 36) u44 44),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64),(R Z4116 u42 42)⟩,⟨Z818,(R u57 Z2080 57),Z3456,Z818⟩⟩,⟨⟨(R u1 Z104 1),Z1217,Z2484,Z3786⟩,⟨Z473,(R u79 Z1589 79),Z2815,Z3955⟩,⟨Z671,(R u101 Z1932 101),Z3297,Z4137⟩,⟨Z934,(R (R Z2222 u105 105) u123 123),Z3551,Z934⟩⟩,⟨⟨Z173,(R u57 Z1251 57),(R Z2619 u59 59),Z3835⟩,⟨Z522,(R Z1655 u92 92),Z2863,(R (R Z4031 u20 20) u60 60)⟩,⟨(R u79 Z768 79),(R u101 Z1986 101),Z3321,Z4164⟩,⟨Z1038,(R u37 Z2287 37),Z3610,Z1038⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1393 u89 89) u123 123),Z2677,Z3884⟩,⟨Z554,(R Z1761 u100 100),(R u57 Z2928 57),Z4071⟩,⟨Z797,(R u36 Z2024 36),Z3415,Z797⟩,⟨(R u85 Z1106 85),Z2387,Z3663,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1112 85),(R Z2406 u15 15),Z3672⟩,⟨(R u79 Z343 79),(R u85 Z1481 85),Z2691,(R Z3900 u20 20)⟩,⟨Z562,(R u36 Z1774 36),(R u122 (R u121 Z2980 121) 122),(R Z4076 u60 60)⟩,⟨(R u79 Z807 79),(R u36 Z2030 36),Z3430,(R u79 Z807 79)⟩⟩,⟨⟨(R u65 Z63 65),Z1182,(R u79 Z2428 79),Z3760⟩,⟨(R u1 Z417 1),(R Z1574 u15 15),Z2776,Z3936⟩,⟨Z618,(R u37 Z1873 37),(R (R Z3232 u59 59) u64 64),(R (R Z4121 u42 42) u60 60)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2170,Z3500,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1222,Z2541,Z3816⟩,⟨Z492,Z1597,Z2832,Z3988⟩,⟨Z707,Z1957,Z3308,(R Z4145 u60 60)⟩,⟨(R Z959 u20 20),Z2256,Z3569,(R Z959 u20 20)⟩⟩,⟨⟨Z184,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2642 u113 113) u123 123),Z3873⟩,⟨(R Z538 u15 15),(R u37 (R u1 Z1672 1) 37),(R Z2885 u64 64),Z4055⟩,⟨(R u79 Z775 79),(R u101 Z1997 101),Z3328,(R u79 Z775 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2356,Z3617,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1133 21),Z2413,Z3718⟩,⟨Z371,(R Z1548 u126 126),(R u37 (R u21 Z2720 21) 37),Z3909⟩,⟨Z576,Z1810,(R u62 (R u57 Z3106 57) 62),Z4095⟩,⟨(R u79 Z811 79),Z2051,Z3436,(R u79 Z811 79)⟩⟩,⟨⟨Z87,Z1197,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3764⟩,⟨(R (R Z455 u89 89) u105 105),(R u79 Z1582 79),(R Z2801 u126 126),Z3945⟩,⟨(R u79 Z645 79),(R u101 Z1890 101),(R (R Z3258 u123 123) u125 125),Z4127⟩,⟨Z883,(R (R Z2194 u44 44) u59 59),Z3517,Z883⟩⟩,⟨⟨Z146,Z1226,(R Z2563 u58 58),Z3825⟩,⟨Z503,Z1614,Z2841,(R Z4011 u60 60)⟩,⟨Z723,(R u37 Z1969 37),(R Z3312 u126 126),(R Z4151 u60 60)⟩,⟨Z971,Z2265,Z3575,Z971⟩⟩,⟨⟨Z284,(R (R Z1364 u28 28) u59 59),Z2647,Z3877⟩,⟨(R u79 Z544 79),(R u101 (R u65 Z1698 65) 101),Z2910,Z4059⟩,⟨Z790,Z2009,Z3339,Z790⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2368,Z3635,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1144 21),(R u79 Z2417 79),Z3724⟩,⟨Z382,Z1553,(R u62 Z2764 62),Z3924⟩,⟨(R (R Z590 u28 28) u44 44),(R u36 Z1819 36),(R u57 Z3118 57),Z4101⟩,⟨Z815,(R Z2058 u100 100),Z3445,Z815⟩⟩,⟨⟨(R u1 Z92 1),Z1213,Z2475,Z3780⟩,⟨Z465,Z1586,Z2812,Z3952⟩,⟨(R u79 Z657 79),Z1905,(R (R Z3263 u123 123) u125 125),Z4133⟩,⟨(R Z906 u20 20),(R Z2218 u105 105),Z3524,(R Z906 u20 20)⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1242 57),(R Z2615 u59 59),Z3830⟩,⟨Z516,(R (R Z1631 u28 28) u64 64),Z2855,(R Z4025 u20 20)⟩,⟨(R u79 Z762 79),(R u37 Z1974 37),Z3317,(R Z4157 u60 60)⟩,⟨Z985,(R Z2273 u100 100),Z3589,Z985⟩⟩,⟨⟨Z288,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u36 Z2659 36),Z3881⟩,⟨Z548,(R Z1737 u42 42),(R u57 Z2925 57),Z4066⟩,⟨Z794,Z2019,Z3395,Z794⟩,⟨(R u21 Z1080 21),Z2382,Z3654,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1169 85),(R u79 Z2424 79),Z3755⟩,⟨Z404,Z1560,(R u62 Z2768 62),Z3931⟩,⟨(R Z614 u92 92),(R (R u36 Z1840 36) u44 44),(R u62 (R (R (R Z3183 u30 30) u46 46) u58 58) 62),(R Z4117 u42 42)⟩,⟨Z819,(R u122 Z2155 122),Z3472,Z819⟩⟩,⟨⟨(R u65 Z117 65),Z1218,Z2485,Z3787⟩,⟨Z476,(R u79 Z1591 79),Z2823,Z3957⟩,⟨(R (R Z694 u30 30) u46 46),(R u101 Z1933 101),Z3298,(R Z4138 u60 60)⟩,⟨Z936,Z2250,Z3563,Z936⟩⟩,⟨⟨Z175,Z1288,(R Z2620 u59 59),Z3854⟩,⟨Z528,Z1656,(R Z2880 u64 64),(R Z4039 u42 42)⟩,⟨(R u79 Z771 79),(R u101 Z1987 101),Z3322,(R Z4166 u60 60)⟩,⟨(R Z1040 u92 92),(R u37 Z2296 37),Z3613,(R Z1040 u92 92)⟩⟩,⟨⟨Z332,(R u21 Z1461 21),Z2678,Z3885⟩,⟨(R u79 Z555 79),Z1765,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4072⟩,⟨(R Z801 u15 15),Z2025,Z3418,(R Z801 u15 15)⟩,⟨(R u85 Z1107 85),Z2388,Z3665,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1128,Z2409,Z3677⟩,⟨(R u79 Z346 79),(R (R Z1496 u89 89) u125 125),(R Z2699 u100 100),Z3902⟩,⟨Z565,Z1782,(R u122 (R u121 Z2982 121) 122),Z4078⟩,⟨(R u79 Z808 79),Z2045,Z3432,(R u79 Z808 79)⟩⟩,⟨⟨(R u65 Z64 65),Z1190,Z2429,Z3761⟩,⟨Z429,(R Z1577 u15 15),Z2791,(R Z3937 u60 60)⟩,⟨(R (R Z639 u5 5) u15 15),(R u37 Z1875 37),(R (R Z3233 u59 59) u64 64),(R Z4123 u42 42)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2188,Z3501,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1223,Z2553,Z3820⟩,⟨Z496,(R u79 Z1598 79),Z2837,(R Z3995 u42 42)⟩,⟨Z719,Z1958,Z3309,Z4147⟩,⟨Z967,Z2259,Z3570,Z967⟩⟩,⟨⟨Z247,Z1341,(R Z2643 u113 113),Z3874⟩,⟨(R u79 Z539 79),(R u37 (R u1 Z1677 1) 37),Z2906,Z4056⟩,⟨Z777,(R u101 Z1998 101),Z3331,Z777⟩,⟨(R u85 Z1060 85),Z2359,Z3618,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1140 21),Z2414,Z3719⟩,⟨Z372,(R Z1549 u126 126),(R u101 (R u85 Z2736 85) 101),Z3914⟩,⟨(R Z587 u44 44),Z1811,(R u62 (R u57 Z3111 57) 62),Z4096⟩,⟨(R u79 Z812 79),Z2052,Z3437,(R u79 Z812 79)⟩⟩,⟨⟨Z88,Z1202,(R (R Z2460 u44 44) u64 64),Z3775⟩,⟨Z459,Z1583,(R Z2804 u126 126),Z3946⟩,⟨(R u79 Z647 79),(R u101 Z1895 101),(R (R Z3259 u123 123) u125 125),Z4129⟩,⟨Z900,(R (R Z2195 u44 44) u59 59),Z3519,Z900⟩⟩,⟨⟨(R u36 Z148 36),Z1227,(R Z2565 u58 58),Z3826⟩,⟨Z510,(R (R Z1627 u28 28) u30 30),Z2849,(R Z4012 u60 60)⟩,⟨(R u79 Z756 79),(R u37 Z1970 37),(R Z3313 u126 126),Z4153⟩,⟨Z972,Z2268,Z3577,Z972⟩⟩,⟨⟨Z285,(R (R Z1365 u28 28) u59 59),Z2648,Z3878⟩,⟨(R u79 Z545 79),Z1712,Z2911,Z4061⟩,⟨Z791,Z2011,Z3341,Z791⟩,⟨Z1076,Z2370,Z3641,Z1076⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1159 85),(R u79 Z2418 79),Z3733⟩,⟨Z400,Z1554,Z2765,Z3925⟩,⟨(R (R Z591 u28 28) u44 44),(R u36 Z1828 36),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),(R Z4114 u42 42)⟩,⟨Z816,(R Z2060 u100 100),Z3446,Z816⟩⟩,⟨⟨(R u1 Z102 1),Z1214,Z2482,Z3783⟩,⟨Z470,(R u79 Z1587 79),Z2813,Z3953⟩,⟨(R u79 Z660 79),(R u37 Z1908 37),Z3295,Z4134⟩,⟨Z921,(R (R Z2219 u105 105) u123 123),Z3525,Z921⟩⟩,⟨⟨(R Z162 u20 20),(R u57 Z1245 57),(R Z2616 u59 59),Z3832⟩,⟨Z520,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2856,(R Z4028 u20 20)⟩,⟨(R u79 Z765 79),Z1983,Z3318,Z4160⟩,⟨Z988,(R Z2274 u100 100),Z3591,Z988⟩⟩,⟨⟨Z289,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2674,Z3882⟩,⟨(R u79 Z550 79),Z1755,(R u57 Z2926 57),(R Z4068 u42 42)⟩,⟨Z795,(R u36 Z2022 36),Z3408,Z795⟩,⟨(R u21 Z1083 21),Z2383,Z3656,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1170 85),Z2425,Z3756⟩,⟨Z405,Z1562,(R u62 Z2770 62),Z3932⟩,⟨(R Z615 u92 92),(R (R u36 Z1842 36) u44 44),(R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64),(R Z4118 u42 42)⟩,⟨Z821,Z2158,Z3488,Z821⟩⟩,⟨⟨(R u65 Z118 65),Z1219,Z2486,Z3789⟩,⟨(R Z481 u42 42),Z1592,Z2824,(R Z3958 u60 60)⟩,⟨(R (R Z695 u30 30) u46 46),(R u101 Z1934 101),Z3299,Z4140⟩,⟨Z954,Z2252,Z3564,Z954⟩⟩,⟨⟨Z178,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2630,Z3861⟩,⟨Z532,(R Z1657 u92 92),(R Z2881 u64 64),(R Z4047 u60 60)⟩,⟨(R u79 Z772 79),(R u101 Z1988 101),Z3323,(R u79 Z772 79)⟩,⟨(R Z1041 u92 92),(R Z2299 u46 46),Z3614,(R Z1041 u92 92)⟩⟩,⟨⟨Z333,(R u21 Z1467 21),Z2680,Z3886⟩,⟨(R u79 Z556 79),(R u36 Z1770 36),(R u122 (R u121 Z2974 121) 122),Z4073⟩,⟨(R u79 Z804 79),Z2026,Z3420,(R u79 Z804 79)⟩,⟨(R u85 Z1108 85),Z2390,Z3666,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u21 Z1130 21),Z2411,Z3680⟩,⟨(R Z349 u69 69),Z1529,(R u37 (R u21 Z2710 21) 37),Z3903⟩,⟨Z566,Z1785,(R u122 Z3090 122),(R Z4081 u42 42)⟩,⟨(R u79 Z809 79),Z2046,Z3433,(R u79 Z809 79)⟩⟩,⟨⟨(R u65 Z66 65),Z1191,Z2435,Z3762⟩,⟨(R u65 Z434 65),(R Z1579 u15 15),Z2792,Z3939⟩,⟨(R (R Z640 u5 5) u15 15),(R u37 (R Z1888 u5 5) 37),(R (R Z3234 u59 59) u64 64),Z4125⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2191 u44 44) u59 59),Z3505,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨Z139,Z1224,Z2554,Z3821⟩,⟨Z498,(R u79 Z1599 79),Z2838,(R Z3996 u42 42)⟩,⟨Z720,(R u37 Z1960 37),Z3310,Z4148⟩,⟨Z969,Z2261,Z3572,Z969⟩⟩,⟨⟨Z261,Z1358,(R (R Z2644 u113 113) u123 123),Z3875⟩,⟨Z542,(R u37 (R u1 Z1678 1) 37),Z2907,Z4057⟩,⟨Z788,(R u101 Z1999 101),Z3333,Z788⟩,⟨(R u85 Z1062 85),Z2362,Z3619,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1142 21),(R u79 Z2415 79),Z3721⟩,⟨Z374,(R Z1551 u126 126),(R u101 (R u85 Z2742 85) 101),(R Z3915 u60 60)⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1813 u100 100),(R u62 (R u57 Z3112 57) 62),(R Z4097 u60 60)⟩,⟨(R u79 Z813 79),Z2053,Z3439,(R u79 Z813 79)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1203 u20 20),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3776⟩,⟨Z460,Z1584,Z2806,(R Z3950 u42 42)⟩,⟨(R u79 Z648 79),(R u101 Z1896 101),(R (R Z3260 u123 123) u125 125),(R Z4130 u60 60)⟩,⟨Z901,(R Z2196 u59 59),Z3521,Z901⟩⟩,⟨⟨(R u36 Z150 36),Z1228,Z2594,Z3827⟩,⟨Z512,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2850,(R Z4019 u20 20)⟩,⟨(R u79 Z760 79),(R u37 Z1971 37),(R Z3314 u126 126),Z4154⟩,⟨Z979,(R Z2270 u100 100),Z3578,Z979⟩⟩,⟨⟨Z286,(R Z1367 u59 59),(R u36 Z2650 36),Z3879⟩,⟨Z546,(R u36 Z1724 36),(R u57 Z2923 57),(R Z4062 u60 60)⟩,⟨Z792,(R u36 Z2016 36),Z3352,Z792⟩,⟨(R u21 Z1077 21),Z2373,Z3652,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1166 85),Z2420,Z3752⟩,⟨Z401,Z1557,Z2766,(R Z3929 u42 42)⟩,⟨(R Z612 u92 92),(R u36 Z1831 36),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),(R Z4115 u42 42)⟩,⟨Z817,(R u57 Z2076 57),Z3452,Z817⟩⟩,⟨⟨(R u1 Z103 1),Z1216,Z2483,Z3784⟩,⟨Z471,Z1588,Z2814,Z3954⟩,⟨(R Z669 u69 69),(R Z1931 u46 46),Z3296,Z4135⟩,⟨Z922,(R (R Z2220 u105 105) u123 123),Z3546,Z922⟩⟩,⟨⟨Z172,(R u57 Z1248 57),(R Z2618 u59 59),Z3833⟩,⟨Z521,(R Z1653 u92 92),Z2859,(R Z4030 u20 20)⟩,⟨(R u79 Z767 79),(R u101 Z1985 101),Z3319,(R Z4162 u60 60)⟩,⟨(R Z1037 u92 92),Z2276,Z3608,(R Z1037 u92 92)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2675,Z3883⟩,⟨(R u79 Z551 79),Z1756,(R u57 Z2927 57),Z4070⟩,⟨Z796,(R u36 Z2023 36),Z3412,Z796⟩,⟨(R u85 Z1104 85),Z2385,Z3660,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1171 85),(R u79 Z2426 79),Z3758⟩,⟨Z406,Z1566,(R u62 Z2771 62),Z3933⟩,⟨(R Z616 u92 92),(R (R u36 Z1843 36) u44 44),Z3211,(R Z4119 u42 42)⟩,⟨Z822,(R u122 Z2159 122),Z3491,Z822⟩⟩,⟨⟨(R u65 Z126 65),Z1220,Z2487,Z3791⟩,⟨Z486,(R u79 Z1595 79),Z2829,Z3960⟩,⟨(R (R Z697 u30 30) u46 46),(R u101 Z1938 101),Z3300,Z4141⟩,⟨Z956,Z2253,Z3566,Z956⟩⟩,⟨⟨Z179,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2639,Z3866⟩,⟨(R Z533 u15 15),(R Z1658 u92 92),(R Z2883 u64 64),Z4050⟩,⟨(R u79 Z773 79),(R u101 Z1995 101),Z3325,(R u79 Z773 79)⟩,⟨(R u21 Z1048 21),(R u101 Z2317 101),Z3615,(R u21 Z1048 21)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1470 u30 30),Z2682,Z3895⟩,⟨(R u79 Z557 79),(R u36 Z1771 36),(R u122 (R u121 Z2975 121) 122),Z4074⟩,⟨(R u79 Z805 79),(R u36 Z2028 36),Z3424,(R u79 Z805 79)⟩,⟨(R u85 Z1110 85),Z2394,Z3668,(R u85 Z1110 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
