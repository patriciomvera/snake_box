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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12886237248) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229469349) (lf 14027432133) (lf 1666398938913718322)) (node (node (lf 95117487743109) (lf 12885778496) (lf 95117487743109) (lf 95117487743109)) (lf 7449485359) (lf 12617996332616565440534) (lf 3211529)) (node (lf 47832446984211) (lf 104465886920854) (lf 193520556703776) (lf 3375445)) (node (lf 12819112087) (lf 1153027620096835744) (lf 876643) (lf 3539325))) (node (node (node (lf 2483200005) (lf 2031779) (lf 2483200005) (lf 2483200005)) (lf 127004935774343) (lf 14027448519) (lf 3113082)) (node (node (lf 13892706439) (lf 1925315) (lf 13892706439) (lf 13892706439)) (lf 35737416622097) (lf 136354006220952) (lf 3522845)) (node (lf 118209782145171) (lf 106115557073053) (lf 57731139264549) (lf 3375457)) (node (lf 999903581216882830) (lf 125907840311429) (lf 1080994218401956012) (lf 13087408144))) (node (node (node (lf 4765048839) (lf 17047027838) (lf 4765048839) (lf 4765048839)) (lf 1044931881915941000) (lf 5436448785) (lf 140203706269886)) (node (node (lf 10403094675) (lf 126458870415456) (lf 10403094675) (lf 10403094675)) (lf 132504104607917) (lf 53332690034775) (lf 3375413)) (node (lf 119307817394327) (lf 140200686117051) (lf 13208364209916567371814) (lf 3408231)) (node (lf 15100813469) (lf 1035941177349128326) (lf 140203907735727) (lf 13087473688))) (node (node (node (lf 1677795333) (lf 13087719478) (lf 1677795333) (lf 1677795333)) (lf 3020201997) (lf 745555) (lf 3162371)) (node (node (lf 3556941829) (lf 139653412798566) (lf 3556941829) (lf 3556941829)) (lf 29140480991253) (lf 15101321423) (lf 3440961)) (node (lf 14698111123) (lf 35738356162593) (lf 7584161895) (lf 3506545)) (node (lf 123708011454609) (lf 1695949) (lf 141303419363537) (lf 13087506460)))) (node (node (node (node (lf 1597573) (lf 14362632278) (lf 1597573) (lf 1597573)) (lf 8412526040113556504708) (lf 14832738501) (lf 17249018089)) (node (node (lf 112711552868493) (lf 139650862661696) (lf 112711552868493) (lf 112711552868493)) (lf 7449468943) (lf 122609976533143) (lf 3522835)) (node (lf 10256777044238822162438) (lf 104465886920854) (lf 141302345474265) (lf 3490133)) (node (lf 14966546583) (lf 680003) (lf 1941613) (lf 3441023))) (node (node (node (lf 11074084997) (lf 12215189558) (lf 11074084997) (lf 11074084997)) (lf 8486322024707295297670) (lf 14966972615) (lf 69826438225983)) (node (node (lf 26940249612297) (lf 2031811) (lf 26940249612297) (lf 26940249612297)) (lf 62126769446929) (lf 8255168603) (lf 3309861)) (node (lf 118209782145159) (lf 851282596235411612) (lf 59930162274341) (lf 3490145)) (node (lf 53328528777241) (lf 5839118407) (lf 62129856897103) (lf 15771762704))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 7583965201) (lf 141304358904033)) (node (node (lf 15944596496403) (lf 16644833376) (lf 15944596496403) (lf 15944596496403)) (lf 132503030800529) (lf 69825498701903) (lf 3506485)) (node (lf 720660063086346376) (lf 12953575599) (lf 131407277777063) (lf 3539303)) (node (lf 12953329809) (lf 7047094343) (lf 8855513644349823500462) (lf 126454038577176))) (node (node (node (lf 92918464454791) (lf 126456051843126) (lf 92918464454791) (lf 92918464454791)) (lf 11879686285) (lf 5570600981) (lf 3252619)) (node (node (lf 99516339626131) (lf 2031851) (lf 99516339626131) (lf 99516339626131)) (lf 1387137825643986964) (lf 17114587355) (lf 3547567)) (node (lf 1279039888305635348) (lf 1441187619047604256) (lf 136904835916005) (lf 3506547)) (node (lf 811043) (lf 1695939) (lf 9445818464107210014928) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 15302156388) (lf 1335443) (lf 1335443)) (lf 56628540137479) (lf 8707854109071898083468) (lf 140754200363224)) (node (node (lf 918828891648401540) (lf 15033983072) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 118761685827734) (lf 3277079)) (node (lf 10268893319) (lf 12685107355) (lf 9445746397716005191840) (lf 3424599)) (node (lf 12819030159) (lf 1613893) (lf 7584194637) (lf 83572547584016))) (node (node (node (lf 11074183301) (lf 14362673238) (lf 11074183301) (lf 11074183301)) (lf 128104984289447) (lf 14966972559) (lf 1720444884026638398)) (node (node (lf 7674566190327676371080) (lf 125358687682646) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849705) (lf 122060556427418) (lf 3162411)) (node (lf 13745439023113) (lf 69823350956091) (lf 13134568226422339960868) (lf 3342691)) (node (lf 35736342700049) (lf 6912794631) (lf 69826438291503) (lf 85772107743256))) (node (node (node (lf 11208417415) (lf 126455917625396) (lf 11208417415) (lf 11208417415)) (lf 1925295) (lf 132505178595473) (lf 141303956250817)) (node (node (lf 15944596496389) (lf 15772450916) (lf 15944596496389) (lf 15944596496389)) (lf 8855301943827497320592) (lf 12913288357382577635406) (lf 3424567)) (node (lf 972865490711134344) (lf 140200551866551) (lf 130857454854310) (lf 3211631)) (node (lf 106113677893785) (lf 1477237857751449668) (lf 62129856946257) (lf 16644243480))) (node (node (node (lf 92919001325701) (lf 16644489270) (lf 92919001325701) (lf 92919001325701)) (lf 15906218149) (lf 186922480205844) (lf 3350935)) (node (node (lf 99516339626117) (lf 139654083887216) (lf 99516339626117) (lf 99516339626117)) (lf 34638307680295) (lf 17114587343) (lf 3457353)) (node (lf 86322065875085) (lf 106115557105825) (lf 136904835915945) (lf 3187075)) (node (lf 55528894341157) (lf 1925339) (lf 9445818464106941382832) (lf 16644276252)))) (node (node (node (node (lf 1409359877) (lf 1925283) (lf 1409359877) (lf 1409359877)) (lf 96218610196615) (lf 7449747535) (lf 8523833435)) (node (node (lf 113809185431687) (lf 15436636262) (lf 113809185431687) (lf 113809185431687)) (lf 16040583343) (lf 136903762043033) (lf 3473689)) (node (lf 118207768879239) (lf 106115557187741) (lf 6913040483) (lf 3211615)) (node (lf 999887088542466190) (lf 565253) (lf 110016382146554406048989228) (lf 98965710602256))) (node (node (node (lf 2617319431) (lf 1376363) (lf 2617319431) (lf 2617319431)) (lf 1044931881915957412) (lf 7583965263) (lf 140754603065566)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 123160135155868) (lf 3178801)) (node (lf 1261021641035644936) (lf 69823216705591) (lf 61029942616135) (lf 3457381)) (node (lf 10625756950164750401552) (lf 118211393151111) (lf 140203907735783) (lf 98966247473176))) (node (node (node (lf 1122313) (lf 16644472884) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 132506252353681) (lf 1157564758855909568)) (node (node (lf 3556974613) (lf 15435915366) (lf 3556974613) (lf 3556974613)) (lf 3959873587) (lf 123710025162959) (lf 3359035)) (node (lf 12550643867) (lf 17114325175) (lf 130857387475110) (lf 3408241)) (node (lf 123708011454621) (lf 1477237857751433224) (lf 13577312605488510992464) (lf 98966515908636))) (node (node (node (lf 15944059559941) (lf 117660629778496) (lf 15944059559941) (lf 15944059559941)) (lf 8707709976289488437388) (lf 1540282755446358086) (lf 3514795)) (node (lf 47830433718291) (lf 1396149973036711958) (lf 193520556818512) (lf 3244363)) (node (lf 8117414157133615939732) (lf 1153027620231151792) (lf 1117024664621465828) (lf 3416479)) (node (lf 99517413531813) (lf 7315529805) (lf 1007667) (lf 12080021539))))) (node (node (node (node (node (lf 1106053) (lf 548899) (lf 1106053) (lf 1106053)) (lf 125905424130181) (lf 14832771277) (lf 2040037)) (node (node (lf 112709673787525) (lf 15772155968) (lf 112709673787525) (lf 112709673787525)) (lf 4228243495) (lf 122610110881991) (lf 3178765)) (node (lf 47832446984199) (lf 12752183462) (lf 123710025179345) (lf 3391829)) (node (lf 14966841505) (lf 1597507) (lf 1007723) (lf 3359103))) (node (node (node (lf 4630683653) (lf 17046683683) (lf 4630683653) (lf 4630683653)) (lf 127005875298439) (lf 14966989007) (lf 25502367852)) (node (node (lf 13892968591) (lf 16107044931) (lf 13892968591) (lf 13892968591)) (lf 62126769446959) (lf 136354476007576) (lf 3244321)) (node (lf 12282159239) (lf 103915996946589) (lf 59930162520101) (lf 3408225)) (node (lf 1318945) (lf 125358017388738) (lf 1067481769849749676) (lf 117657408552976))) (node (node (node (lf 9597689991) (lf 100067638165556) (lf 9597689991) (lf 9597689991)) (lf 10994736881380318609442) (lf 62128917192781) (lf 141304358969585)) (node (node (lf 10403111059) (lf 15033262176) (lf 10403111059) (lf 10403111059)) (lf 132503030833297) (lf 69825498701915) (lf 3391797)) (node (lf 119307280507017) (lf 106115691372719) (lf 13208337187768711561254) (lf 3424615)) (node (lf 10805780625) (lf 5436399685) (lf 140203773452495) (lf 117657945423896))) (node (node (node (lf 1677860873) (lf 117659958689846) (lf 1677860873) (lf 1677860873)) (lf 7315234853) (lf 679955) (lf 3187075)) (node (node (lf 83417800140907063963435012) (lf 16107044971) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 169328347856932) (lf 17114603743) (lf 3473729)) (node (lf 14698373275) (lf 175926223028272) (lf 7584161893) (lf 3539313)) (node (lf 303139) (lf 1679555) (lf 141303419363505) (lf 117658213859356)))) (node (node (node (node (lf 1204359) (lf 15033172003) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 13758931085) (lf 17249018073)) (node (node (lf 95118293049477) (lf 14362001475) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 122060287959238) (lf 3178773)) (node (lf 10268893331) (lf 4228341811) (lf 141302345441489) (lf 3539285)) (node (lf 12819062927) (lf 811075) (lf 7584194661) (lf 3473791))) (node (node (node (lf 13221568645) (lf 12886278208) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 16040714439) (lf 1720444884832075870)) (node (node (lf 82209907429036952849072136) (lf 17046683715) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11216124826914795126800) (lf 6376087579) (lf 3227943)) (node (lf 7896026202252887867526) (lf 864795044384964764) (lf 13134568226422340206660) (lf 3514795)) (node (lf 35736342732817) (lf 6912860231) (lf 62129856897071) (lf 131951059927056))) (node (node (node (lf 10134610055) (lf 117659824472116) (lf 10134610055) (lf 10134610055)) (lf 1925293) (lf 62128917192721) (lf 141304358904001)) (node (node (lf 1677893651) (lf 139653010145376) (lf 1677893651) (lf 1677893651)) (lf 132504104607889) (lf 69825364451415) (lf 3522869)) (node (lf 7969714099905612644488) (lf 140200686117039) (lf 128108608413863) (lf 3342697)) (node (lf 15100813457) (lf 5436399625) (lf 9372026984762365821102) (lf 10201423896))) (node (node (node (lf 92919001325703) (lf 12214689846) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 22817685572) (lf 3260675)) (node (node (lf 86321931657349) (lf 17046683755) (lf 86321931657349) (lf 86321931657349)) (lf 169328347742228) (lf 140202699579599) (lf 3375433)) (node (lf 1279039888305635340) (lf 175926222913568) (lf 128108608659625) (lf 3539315)) (node (lf 1351843) (lf 1794255) (lf 9445818464107210014896) (lf 10469859356)))) (node (node (node (node (lf 1597587) (lf 15435874339) (lf 1597587) (lf 1597587)) (lf 10846928735012479320070) (lf 1695823) (lf 1040507)) (node (node (lf 918828892453707908) (lf 15301640259) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 122060220711062) (lf 3375385)) (node (lf 12282175639) (lf 12819325083) (lf 9445746397716005126304) (lf 3473751)) (node (lf 14966841495) (lf 630853) (lf 7584194605) (lf 85771570872336))) (node (node (node (lf 7231862348606289805445) (lf 15033761888) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447402121) (lf 16040714383) (lf 141304358887647)) (node (node (lf 7674638256168252850316) (lf 126458199326806) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783057) (lf 123709890977949) (lf 3244331)) (node (lf 10330320810210796666888) (lf 35738356211759) (lf 1062977070777794724) (lf 3375461)) (node (lf 53328528744465) (lf 56630687948871) (lf 110620845065368920025317422) (lf 10200834072))) (node (node (node (lf 13355901063) (lf 12080472116) (lf 13355901063) (lf 13355901063)) (lf 1532067) (lf 132506252353741) (lf 141303956119745)) (node (node (lf 29139004497941) (lf 131956697071716) (lf 29139004497941) (lf 29139004497941)) (lf 3691421747) (lf 123710025195735) (lf 3473719)) (node (lf 972865490711117960) (lf 17114325179) (lf 1071984270166769830) (lf 3285391)) (node (lf 123705863938201) (lf 1477224662940811272) (lf 62129856946225) (lf 139648178307096))) (node (node (node (lf 92919001391241) (lf 139650191573046) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 22817570836) (lf 3416479)) (node (node (lf 810733704834072708) (lf 17047683198) (lf 810733704834072708) (lf 810733704834072708)) (lf 34638307680279) (lf 9371954918371161194702) (lf 3490121)) (node (lf 103914386186389) (lf 141300197728433) (lf 132506789388457) (lf 3219847)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 9445818463007429755056) (lf 139648446742556)))) (node (node (node (node (lf 2483101701) (lf 16107044899) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 6375989319) (lf 8523833403)) (node (node (lf 11745239183) (lf 876611) (lf 11745239183) (lf 11745239183)) (lf 16040452239) (lf 136904298930329) (lf 3490073)) (node (lf 118209782161559) (lf 103916399665309) (lf 106993846205060452603936802) (lf 3244383)) (node (lf 999903581619568790) (lf 6778560517) (lf 132507057823949) (lf 100065222246416))) (node (node (node (lf 4764803079) (lf 1925288) (lf 4764803079) (lf 4764803079)) (lf 8560081976655523119240) (lf 62128917192783) (lf 140754603065534)) (node (node (lf 1543675923) (lf 16644751446) (lf 1543675923) (lf 1543675923)) (lf 97318390276241) (lf 121510666272924) (lf 3244337)) (node (lf 1261025489527685128) (lf 69823216672815) (lf 61029942616103) (lf 3506533)) (node (lf 10805813401) (lf 127008023044231) (lf 132507192058063) (lf 100065759117336))) (node (node (node (lf 1140924423) (lf 139650057355316) (lf 1140924423) (lf 1140924423)) (lf 3288703013) (lf 1080987069898670284) (lf 1157564758855778496)) (node (node (lf 29139004465157) (lf 15772467302) (lf 29139004465157) (lf 29139004465157)) (lf 3691405331) (lf 140202833862871) (lf 3350935)) (node (lf 14698127515) (lf 17114325167) (lf 1908841) (lf 3441009)) (node (lf 106113677861009) (lf 647245) (lf 13577312605488510992432) (lf 100066027552796))) (node (node (node (lf 42333143965709) (lf 123158187999296) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 1540282755446358038) (lf 3547567)) (node (lf 30238247673863) (lf 1396146124410372118) (lf 193520556818464) (lf 3293515)) (node (lf 8117414157133615939724) (lf 1153027620231151776) (lf 1080992019110461608) (lf 3441021)) (node (lf 95119098552453) (lf 5436448781) (lf 811091) (lf 12080930868))))) (node (node (node (node (node (lf 1204357) (lf 1335363) (lf 1204357) (lf 1204357)) (lf 99517413499013) (lf 15906513101) (lf 2039989)) (node (node (lf 95118293082253) (lf 131954281152576) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 122610110881943) (lf 3244303)) (node (lf 10256632912558071889926) (lf 12752183446) (lf 141302345490649) (lf 3424597)) (node (lf 10403111055) (lf 565315) (lf 1941739) (lf 3383707))) (node (node (node (lf 9463472261) (lf 17046986878) (lf 9463472261) (lf 9463472261)) (lf 6715398561535624495238) (lf 16040730831) (lf 3113068)) (node (node (lf 927837190414786694) (lf 16107724912) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416605713) (lf 1794139) (lf 3178789)) (node (lf 14429642887) (lf 864795044787683500) (lf 55531981545509) (lf 3440993)) (node (lf 18143888220177) (lf 112163408068740) (lf 1957999) (lf 123154966773776))) (node (node (node (lf 10134560903) (lf 105565196386356) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 7584096337) (lf 141304358969569)) (node (node (lf 84672462880915) (lf 15772418144) (lf 84672462880915) (lf 84672462880915)) (lf 106114751733905) (lf 53332690001999) (lf 3424565)) (node (lf 119307280490633) (lf 12953575607) (lf 13208364209916567142438) (lf 3457383)) (node (lf 12953329817) (lf 7047012421) (lf 140203773452463) (lf 123155503644696))) (node (node (node (lf 9739988966106397196292) (lf 123157516910646) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879686309) (lf 6107619411) (lf 3195139)) (node (node (lf 86321931657363) (lf 16108052592) (lf 86321931657363) (lf 86321931657363)) (lf 169328347856916) (lf 140202699612375) (lf 3506497)) (node (lf 981886983818403986) (lf 175926223028256) (lf 1621357445551800420) (lf 3359091)) (node (lf 319523) (lf 1794253) (lf 141303419347177) (lf 123155772080156)))) (node (node (node (node (lf 1335431) (lf 15033720928) (lf 1335431) (lf 1335431)) (lf 30239724199943) (lf 14832738445) (lf 16712016089)) (node (node (lf 112710479093893) (lf 14362894422) (lf 112710479093893) (lf 112710479093893)) (lf 12819243183) (lf 999917878962077846) (lf 3162391)) (node (lf 100615582834835) (lf 11585104751532957909018) (lf 9445746397716005191888) (lf 3359063)) (node (lf 14966546575) (lf 1614019) (lf 62129722662989) (lf 3506559))) (node (node (node (lf 10000375941) (lf 1376323) (lf 10000375941) (lf 10000375941)) (lf 92919941079177) (lf 13893165199) (lf 1720444884832075838)) (node (node (lf 97316510998665) (lf 17047249022) (lf 97316510998665) (lf 97316510998665)) (lf 106114751783081) (lf 14832853147) (lf 3309863)) (node (lf 1253401) (lf 1564735) (lf 13134568226422340206628) (lf 3539297)) (node (lf 53328528777233) (lf 6912925767) (lf 69826572574799) (lf 16644177936))) (node (node (node (lf 11208351879) (lf 123157382692916) (lf 11208351879) (lf 11208351879)) (lf 1433763) (lf 132506252353743) (lf 141304358772929)) (node (node (lf 1946329107) (lf 126459138850916) (lf 1946329107) (lf 1946329107)) (lf 8855301943827497320616) (lf 69825364418639) (lf 3359031)) (node (lf 972865490711134356) (lf 17114341567) (lf 131407143297191) (lf 3309933)) (node (lf 15101075617) (lf 7047094341) (lf 9372022478413690945710) (lf 15771828248))) (node (node (node (lf 84122371432581) (lf 15772074038) (lf 84122371432581) (lf 84122371432581)) (lf 12684992677) (lf 22817685524) (lf 3293443)) (node (node (lf 99516339658901) (lf 17047576702) (lf 99516339658901) (lf 99516339658901)) (lf 103366241058964) (lf 14967038159) (lf 3408201)) (node (lf 1279039888305586188) (lf 106115691421873) (lf 136905372803303) (lf 3252619)) (node (lf 1368227) (lf 1925327) (lf 8892402629997261095088) (lf 15771861020)))) (node (node (node (node (lf 873787397950718084) (lf 15436374118) (lf 873787397950718084) (lf 873787397950718084)) (lf 10847144907794593103878) (lf 5436465223) (lf 1007707)) (node (node (lf 1216014783430647814) (lf 15302418532) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16040452263) (lf 136904298930391) (lf 3408153)) (node (lf 14429659287) (lf 104466222637210) (lf 9445746397715736690848) (lf 3490135)) (node (lf 14966841487) (lf 6778626117) (lf 7315693645) (lf 10939924496))) (node (node (node (lf 1105927) (lf 15302197348) (lf 1105927) (lf 1105927)) (lf 128104984289417) (lf 1712209) (lf 141304358887615)) (node (node (lf 7674638256168252850312) (lf 14362173526) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607919) (lf 123709890863261) (lf 3309867)) (node (lf 10330320810210796666888) (lf 69823350956087) (lf 1892455) (lf 3391845)) (node (lf 53330676293657) (lf 56630687883271) (lf 110621361578709332567638062) (lf 10939990040))) (node (node (node (lf 13356032135) (lf 15772057652) (lf 13356032135) (lf 13356032135)) (lf 1925307) (lf 123709085556881) (lf 141303419248833)) (node (node (lf 1946361877) (lf 16644866148) (lf 1946361877) (lf 1946361877)) (lf 3959857203) (lf 140202833862875) (lf 3506487)) (node (lf 1269787) (lf 12819292335) (lf 127558852591782) (lf 3342703)) (node (lf 106113677893777) (lf 1477237857080344584) (lf 62129722695761) (lf 10940022812))) (node (node (node (lf 756688309476966532) (lf 12885450816) (lf 756688309476966532) (lf 756688309476966532)) (lf 15906349229) (lf 1761367) (lf 3449251)) (node (lf 1237015) (lf 34638307581975) (lf 1843297) (lf 3162443)) (node (lf 6936696433977169445004) (lf 141300197728417) (lf 136904835899561) (lf 3375485)) (node (lf 10773132750418740527108) (lf 1679437) (lf 1007715) (lf 1376291)))) (node (node (node (node (lf 4630585349) (lf 16107462768) (lf 4630585349) (lf 4630585349)) (lf 100616656707719) (lf 7449731143) (lf 25502367852)) (node (node (lf 13892722831) (lf 1925187) (lf 13892722831) (lf 13892722831)) (lf 8781505959783715618958) (lf 136354476007638) (lf 3522841)) (node (lf 12282159251) (lf 106115557138605) (lf 1876069) (lf 3318163)) (node (lf 999903581619568782) (lf 6778626117) (lf 132507057823917) (lf 105562780467216))) (node (node (node (lf 2617434119) (lf 16107503728) (lf 2617434119) (lf 2617434119)) (lf 1044928033423917192) (lf 6510223437) (lf 140754602934462)) (node (node (lf 82814444134824463330082835) (lf 139652339056726) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030833321) (lf 123160135041180) (lf 3309873)) (node (lf 1261025489527668744) (lf 106115691405495) (lf 57731273252903) (lf 3539301)) (node (lf 10805813393) (lf 1035945575865442498) (lf 132507192058031) (lf 105563317338136))) (node (node (node (lf 1677795335) (lf 105565330604086) (lf 1677795335) (lf 1677795335)) (lf 3288702989) (lf 1080978823360118928) (lf 1157564758318907584)) (node (node (lf 1946329093) (lf 131956831289446) (lf 1946329093) (lf 1946329093)) (lf 92484965266054652776169490) (lf 15101321431) (lf 3375425)) (node (lf 102814874558611) (lf 9371810785588751548590) (lf 62129454243941) (lf 3457393)) (node (lf 123705863905425) (lf 745549) (lf 13577312605488242360368) (lf 105563585773596))) (node (node (node (lf 9887797121270329483268) (lf 125357211287616) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 1540278906820018198) (lf 3383707)) (node (lf 47830433718279) (lf 1396149973036613654) (lf 1585320401457250336) (lf 3342667)) (node (lf 8117414157133615890572) (lf 9445602264933595480224) (lf 893035) (lf 3473789)) (node (lf 125905692598437) (lf 7315497029) (lf 811059) (lf 12215148598))))) (node (node (node (node (node (lf 1335429) (lf 14362001443) (lf 1335429) (lf 1335429)) (lf 125906229436549) (lf 14027432077) (lf 1876149)) (node (node (lf 112710479126669) (lf 16644571200) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 119311441649815) (lf 3457297)) (node (lf 10256777027746147745798) (lf 12282282134) (lf 123709890961617) (lf 3473749)) (node (lf 12819062935) (lf 581699) (lf 1958123) (lf 3408255))) (node (node (node (lf 10000343173) (lf 12080971828) (lf 10000343173) (lf 10000343173)) (lf 8486285992611741450374) (lf 14027448463) (lf 2089087)) (node (node (lf 44533509398541) (lf 2031683) (lf 44533509398541) (lf 44533509398541)) (lf 62126769446957) (lf 6376087635) (lf 3227941)) (node (lf 14429905047) (lf 864795044787683484) (lf 59930430971941) (lf 3473761)) (node (lf 35736342732825) (lf 1630279) (lf 69826572574823) (lf 125353990062096))) (node (node (node (lf 11208302727) (lf 12080144436) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 6510223377) (lf 141304358969537)) (node (node (lf 1220629) (lf 131956428636256) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 69825498701911) (lf 3473717)) (node (lf 119307817394313) (lf 140200686117047) (lf 13208364209366475784230) (lf 3506535)) (node (lf 15100813465) (lf 4765294601) (lf 140203773255855) (lf 125354526933016))) (node (node (node (lf 84122371432583) (lf 125356540198966) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 5839151123) (lf 3227907)) (node (node (lf 99516071190675) (lf 2031723) (lf 99516071190675) (lf 99516071190675)) (lf 1387137825643986964) (lf 14967070935) (lf 3522881)) (node (lf 1286173) (lf 1441187619047604256) (lf 132506789404901) (lf 3391859)) (node (lf 417827) (lf 1925325) (lf 141303419314353) (lf 125354795368476)))) (node (node (node (node (lf 1597575) (lf 15301640227) (lf 1597575) (lf 1597575)) (lf 56628540203047) (lf 15906480269) (lf 141303956185305)) (node (node (lf 112711552966797) (lf 15033172035) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 122060287959190) (lf 3211543)) (node (lf 118207768879251) (lf 12819341499) (lf 8302034753247350751392) (lf 3408215)) (node (lf 14966841499) (lf 1630403) (lf 62129722662957) (lf 3539327))) (node (node (node (lf 13221601413) (lf 1597608) (lf 13221601413) (lf 13221601413)) (lf 97318121824393) (lf 16040845519) (lf 1720444884831944766)) (node (node (lf 6493974569610265067656) (lf 123159664394326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 14967070875) (lf 3326247)) (node (lf 18143619768341) (lf 35738356244535) (lf 13134550210374361710628) (lf 3228003)) (node (lf 53330676293661) (lf 5839052807) (lf 69826438291535) (lf 139647641436176))) (node (node (node (lf 13355835527) (lf 125356405981236) (lf 13355835527) (lf 13355835527)) (lf 1532079) (lf 123709085573265) (lf 141303956250849)) (node (node (lf 3556941843) (lf 15301697636) (lf 3556941843) (lf 3556941843)) (lf 8855234388183685070992) (lf 12913288357932669026382) (lf 3408183)) (node (lf 972861642219094152) (lf 12819325111) (lf 130857454854342) (lf 3342701)) (node (lf 88521223381137) (lf 5436383241) (lf 1974385) (lf 131951596797976))) (node (node (node (lf 92918464454789) (lf 131953610063926) (lf 92918464454789) (lf 92918464454789)) (lf 11611185293) (lf 186922480205844) (lf 3326211)) (node (node (lf 99516071190661) (lf 16644964464) (lf 99516071190661) (lf 99516071190661)) (lf 1499191) (lf 17114587351) (lf 3424585)) (node (lf 88521223397525) (lf 141300197744817) (lf 132506789404841) (lf 3449251)) (node (lf 1351717) (lf 1794243) (lf 9445818464107209818288) (lf 131951865233436)))) (node (node (node (node (lf 1089541) (lf 1335403) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 6376005711) (lf 1007675)) (node (node (lf 9731956871) (lf 15435874371) (lf 9731956871) (lf 9731956871)) (lf 12819226767) (lf 123709622509721) (lf 3424537)) (node (lf 100615582834823) (lf 106115557187765) (lf 9445746396616225063072) (lf 3539287)) (node (lf 855771900466610318) (lf 827461) (lf 7315693613) (lf 11275468816))) (node (node (node (lf 1543577607) (lf 15436415078) (lf 1543577607) (lf 1543577607)) (lf 792726454291169416) (lf 6510223439) (lf 141304358756543)) (node (node (lf 7674638256168252833928) (lf 15772336214) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849681) (lf 123160135155916) (lf 3326251)) (node (lf 1261025489527685140) (lf 69823350956079) (lf 57731273482279) (lf 3424613)) (node (lf 53330676293649) (lf 127008023109831) (lf 110621361574202983892762670) (lf 11275534360))) (node (node (node (lf 7305658333200028598407) (lf 131953475846196) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944579064430754) (lf 132505178579089) (lf 1157564758855909600)) (node (node (lf 1677893637) (lf 139653278580836) (lf 1677893637) (lf 1677893637)) (lf 3557187603) (lf 15101321435) (lf 3522871)) (node (lf 10537361555) (lf 140200551833775) (lf 1071984270166769830) (lf 3375473)) (node (lf 123705863938193) (lf 1477237857751449608) (lf 62129722695729) (lf 11275567132))) (node (node (node (lf 1155085) (lf 13087801408) (lf 1155085) (lf 1155085)) (lf 15906218125) (lf 52232641372183) (lf 3482023)) (node (lf 30238247673875) (lf 1396149973036711974) (lf 53332689952801) (lf 3195211)) (node (lf 8117288054694580748428) (lf 869299194305052832) (lf 136905372803241) (lf 3391869)) (node (lf 10773348923200854310916) (lf 5436448837) (lf 1007699) (lf 1376419)))) (node (node (node (node (lf 2483134469) (lf 2031651) (lf 2483134469) (lf 2483134469)) (lf 127005875314855) (lf 7449862223) (lf 25502367852)) (node (node (lf 11745222791) (lf 1597547) (lf 11745222791) (lf 11745222791)) (lf 1450033) (lf 123159866687640) (lf 3391773)) (node (lf 14429642899) (lf 106115557138589) (lf 59930430972003) (lf 3342687)) (node (lf 999903581619536014) (lf 6778560517) (lf 130307497500845) (lf 9664225296))) (node (node (node (lf 4764917767) (lf 2031784) (lf 4764917767) (lf 4764917767)) (lf 1044931881915957384) (lf 7583965261) (lf 1153061708313116862)) (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 1826911) (lf 3227955)) (node (lf 119307280507029) (lf 12953575611) (lf 13208364209916567371846) (lf 3359079)) (node (lf 12953329821) (lf 963883583311200390) (lf 140203907735759) (lf 10201096216))) (node (node (node (lf 13745036271621) (lf 12214362166) (lf 13745036271621) (lf 13745036271621)) (lf 7315267629) (lf 712787) (lf 1157561459784024256)) (node (node (lf 3557007381) (lf 16644882534) (lf 3557007381) (lf 3557007381)) (lf 1482805) (lf 140202833862863) (lf 3408193)) (node (lf 12550627475) (lf 1581121) (lf 7047274597) (lf 3482023)) (node (lf 123708011454617) (lf 12175328519692063703106) (lf 13577312604388730732592) (lf 10469531676))) (node (node (node (lf 86321394720901) (lf 126456722931776) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 1540282755446259734) (lf 3178761)) (node (lf 47832447000599) (lf 11437260579116744491030) (lf 1585320401457250336) (lf 3391821)) (node (lf 10805797015) (lf 1153027620231053472) (lf 909419) (lf 3506557)) (node (lf 99517145063557) (lf 12249124497688531337228) (lf 679987) (lf 12885426211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11e247ac3ad08f1 0x1c921d9c3b3098a 0xbb247bc6970ede 0x81607882050646) (w 0x23e607881ff05d9 0x11ea47dc6130c5d 0x9bc0ba48fd88be 0x17dc23548ff84da)) (q (w 0x1dec38389018c3a 0x1cdc39c86750cee 0x162c1cb85630a62 0xd041a582569207) (w 0x24162fb862e8683 0x1d64483c7790e69 0xb4c06c82e49213 0x24363c2870c9217))) (q (q (w 0x244623f890f8dd6 0x1a4c489c7850d99 0x364169813705f2 0x245e3bc8776922b) (w 0x246e30e89198e46 0x1a940fb491d89f6 0x247e00086610cc6 0x4da490c29b0149)) (q (w 0x169c316492381fe 0x18bc2fc82f8924b 0x19d433c87890daa 0x11ea493c7110e2a) (w 0xb4c17c49298bfe 0x24b622f846c9257 0x1e0a497c115091d 0x24ce3ba89318f0a)))) (q (q (q (w 0x24d608581110029 0x245c3ac493780fe 0x24ee2ec861d1273 0x24f62ff80d305c9) (w 0x95a49fc1c702a1 0x5424a0c33f0692 0x146429f4943838a 0x1c8c3bc869e928b)) (q (w 0x1c343c28700928f 0x19f43b286009293 0x1b7a4a5c7010ecb 0x1a7e34f894d8ef2) (w 0x65a4a7c7730ded 0x1e143904951869a 0x13fc4aac78312a7 0x25664a4846e92af))) (q (q (w 0x1b124adc35b04ad 0x250c43d495d8ede 0x18f24afc151038e 0x258e2778961869a) (w 0x25963a2875f0e25 0x259e1a6834510e5 0x14ba4b4c3590601 0xd64182496b8bf6)) (q (w 0x25be3bc870292db 0x254c38649718e46 0x19cc391850092a7 0x254c23c49738e06) (w 0x25de395872892eb 0x253436149798dca 0x22244b6885c92f7 0x25fe309862a92fb))))) (q (q (q (q (w 0xb9a4c0c76f0e09 0x260e38486790d92 0x18aa4c2c4dd091d 0x7144a849878bee) (w 0x2626309862c92a3 0x184c4c5c3350c5d 0x263e1108056931b 0x1e0c33e86dd06d1)) (q (w 0x250c0dd87dc9323 0x1e143ba499382a2 0x4163478104932b 0x1b7227ec4ab09f9) (w 0x6ec0cb468f9226 0x266615c8256932f 0xb9a4cdc1bb0331 0x1e143ab499d85a6))) (q (q (w 0x268616385ea933f 0xf7c35a871d0df5 0x87418349a38486 0x269e3028826934b) (w 0xc124d4c1f905d9 0xd341bf49ab865a 0x19c435b49ad838a 0x241423c46b78486)) (q (w 0x26c610e8300935f 0x87402b49b3868a 0x26de277892e936b 0x123a4dcc5a70c61) (w 0x1de436149bb8306 0x20844548014937b 0x26fe39586c89153 0x1d7c38349c18e12)))) (q (q (q (w 0x271623789c38e72 0x55c06249c78a5e 0x272e10b83009393 0x18c24e6c35104ad) (w 0x25ec1b549919322 0x27462ff8470939f 0x1c224e9c97308e5 0x270423749d58e56)) (q (w 0x27661a2830493af 0x21ea4edc2c70481 0x8f24eec1d303a2 0x1cfa4efc1eb03da) (w 0x278e39989e18f0a 0x90a4f2c6190c5d 0x138c28a46b58d6a 0x267c3c149e7838e))) (q (q (w 0x8fa4f4c62d133f 0x10ac2e649eb8442 0x27be163837e93db 0x27c608c810f0029) (w 0x454404888d1269 0x7b418387fc93e7 0x45c086801493eb 0xd924fbc8ad10e6)) (q (w 0x25743bd49f98d1e 0x34c31082e512bb 0x27f63b7877a93f7 0x22f24ffc95d0c41) (w 0x184c2c588b90c86 0x20c2500c6210c4a 0x24cc30f4a03843e 0xbdc4898774940b)))))) (q (q (q (q (q (w 0x281e30983350c42 0x52504c33505ed 0xbda505c0eb01ca 0x1dda506c33513f2) (w 0x283e1b2894d929a 0x13ca508c0eb02a5 0x67c0cb8429095e 0x28562ff82e49427)) (q (w 0x16cc1ef894f0ea1 0x1e2438a89ae942f 0x1b4436a86750cf2 0x26be19a84c705ee) (w 0x1e2450cc76f0e21 0x262c50ec4791437 0x131c4d785f90bfe 0x287e3b786ee935f))) (q (q (w 0x288e1eb8a218e4a 0x1dbc3684a2589fe 0xbdc513c7890da3 0x1db43334a298c5e) (w 0x28b600086b31457 0xf7c0008a2b0df1 0x246e48d84f89457 0x28be33987770c41)) (q (w 0x1404518c9190c41 0x1eec10f87b69467 0x28de16982e2946b 0x1bb251cc4c708f1) (w 0xf4451dc7030ef2 0x28fe19a8368947b 0xbda520c5fd05ed 0x25543174a4385a6)))) (q (q (q (w 0x664189835c948b 0x291e07a835d833e 0x1f4a337c6710cdd 0x194432187bd140e) (w 0x68c4e9467185a6 0x158c3e74a49818e 0x180c3dc87c70ce2 0x292e3dd820b0c0a)) (q (w 0x1cd423585fb0a55 0x1bb439ac6730e06 0xe5c3e783d10b16 0x180c3dc87c70ce2) (w 0x82c1d38a4b0c0a 0x18143dc4a4b8f76 0x292c22287cf0ce2 0x19c6105821f0f76))) (q (q (w 0x292e3c6897709f1 0x18aa338c6710f6d 0x1e2427c861d0ba2 0x19f433a87210eea) (w 0x1c4623c870d0e22 0x1b54526c72b0e29 0x29463ba8620949f 0x11e4529c70d0cfa)) (q (w 0x290a52ac61308be 0xcd45144a57866a 0x296e06f846c94b3 0x188252ec5e90f9d) (w 0x19f43ba8a5f8c26 0x298626384790e1a 0x13fa531c45f074e 0x24642804a65888a))))) (q (q (q (q (w 0x82c5038a3494cf 0x19d4382846b0bfe 0x28d630986210ef6 0xdfc0cf82c50149) (w 0x121c24182f7065a 0x87c10d86110f76 0x1dd433e86cd0f6e 0x19c42a580550416)) (q (w 0xe5c51a87bd076e 0x180c3e38a630f86 0x1c142354a638fa6 0x1dec53186750bfe) (w 0x1f1c1cb86130c42 0x2972531c7d30c06 0x187421a84450b12 0x19d4391877b0a02))) (q (q (w 0x297638187050ce6 0x11cc06f81bf0f61 0x1ef453181a314ba 0x1f1c3098397146a) (w 0x1f4c30286030f72 0x28d6338854d0a96 0x29763e184ef0c71 0x1b545214a6388be)) (q (w 0xcb423c87150cf2 0xe9c10f87bb14ba 0x18143dc8a630416 0x28d431c863b097e) (w 0xd92338c54d0ce2 0x297627d8a3592f2 0x13ea338c6710f6d 0xe5c43e497592ea)))) (q (q (q (w 0x29a61c783be94c7 0x29ae02a84ef0852 0x29b6433858b10dd 0x1882537c45f08f1) (w 0x25ec1b24a71941e 0x290a53ac2e514e7 0x29de3ba867d0d9a 0x6d453cc4450a01)) (q (w 0x19cc3918a77108a 0x29ac31c4a778eee 0x28c427d4a6b8a9a 0x17c413585e894f7) (w 0x29fe4a984fa94fb 0x120e30884830c71 0x2a062f48a7d0b45 0x18e4541c429077d))) (q (q (w 0x2a1e24f8610950b 0xbea544c94d0c3d 0x164c30f4a8b949e 0x1bce39586f2951b) (w 0x1a722e9c5d30c3d 0x2a3e09e869d8cf6 0xe041bf83211281 0xc641bd4a91837e)) (q (w 0x2a4e15c82571282 0x215a54ac39708e5 0x26862c4858b1342 0x28fa549c1bf1525) (w 0x2a4c4228a3f836a 0x21543bb86730dbe 0xe5c1e94a97853e 0xb2421a879900c6))))))) (q (q (q (q (q (q (w 0x16242c588570bd2 0x184c1d38a970c3a 0x162c2f58856952f 0x17c442b4a998b12) (w 0xcd42808a77086a 0x1c8c5488845036a 0x2a6430e87770ce6 0x152c10581ed152e)) (q (w 0x87c421821b0a9a 0x29de309860510aa 0x29da54bc39708d5 0xa7c51f4a778dde) (w 0x18744d08a99108a 0x268630986e10ef6 0x2a5451fc0d50fb1 0x268433a870514ee))) (q (q (w 0x152c302884310b6 0x14024d0c21f0a9a 0x180c4274a77886a 0x1dea4d0c9a11533) (w 0x2a762398a9b9302 0x2a7e31085f708d9 0x19d433c877b0e12 0x242c550c6c50d92)) (q (w 0x1c1450a846c9547 0x3643bd86750d8a 0x2a960df837a942b 0x199e33486670001) (w 0x184c334ca150c41 0x28545518872942b 0x87c30289a101b2 0x19d4382846c9343)))) (q (q (q (w 0xb943bd85ff1547 0x2102553caa10c42 0x2aa63388a6b1342 0x117c23689491471) (w 0x17a621a85e89557 0x1882556c1b30a01 0x2abe38286750ef6 0x3641cb8ab188e6)) (q (w 0x2ad630188349567 0x268455486131566 0x168a554c67114d6 0x168e2f585f1080a) (w 0x269a55bc1590335 0x2aa43388a6b1342 0x269e1cb884e9343 0x1d52554c669104d))) (q (q (w 0x16242f64ab98d6e 0x2aee280861d086a 0x19cc33a87230ef6 0x2aea33ac7030e0a) (w 0x219a55dc7210eea 0xff430e4abd872e 0x2b0630289a6957f 0x1b7455d829f06d1)) (q (w 0x19a43018ac09577 0x31c2394ac18c26 0x2b1622387989587 0x2aa236bc67b0dad) (w 0x1b7c1b44aa98c26 0x1c0c33a8673053e 0x1b3417b85ff08d6 0x210c19a8abb0cfa))))) (q (q (q (q (w 0x152c1058aa9043e 0xd7c32e81b50a9a 0x19a456084f50c4e 0x95a33ac6050c26) (w 0x19d43384aa98436 0x194442b46759342 0x213c422858b1577 0x267606c899c9583)) (q (w 0x90a365c67b0d95 0x1bb41e84a2d945a 0x1ddc2b184450ce6 0x269c328861d10ae) (w 0x2b0642788451582 0x184c1d38603142a 0x19d633a89a10ce2 0x2ab250aca210a01))) (q (q (w 0x2a841724aad888a 0x364564c5f9158f 0x2b2e41386698cd2 0x11ca566c6431111) (w 0x158c2228397147a 0xf42567c8f111ae 0x19dc3788563088a 0x298c44284730e0e)) (q (w 0x19de567864710fa 0x19de33b86511599 0x90a566c6690ce1 0x2a6c23646b38d66) (w 0x14aa569c61d15a3 0x1be41ef4ad58bea 0x2b5e18b82568df3 0x1bb233ac6050ce9)))) (q (q (q (w 0xe5c1e8861d122e 0x1fbc2b184450b16 0xc6c12b4ad98fce 0x2534312431b8646) (w 0x11ac2fb8620929b 0x2b6e33987030eee 0x1c9c3aec75f0eb9 0x2b7e28085df15bb)) (q (w 0x2b862808a2107a1 0x11141cb8ae38ac6 0x6d42228ae295cb 0x191c321884510ae) (w 0x181442d884f134e 0x26843018acd0cea 0xf42338c671074e 0x216a33ac3970ac6))) (q (q (w 0x11144e949a18c0a 0x1b0c3bc8694959b 0x2b9e48386ec95c7 0x1b9c2ef867b0ec5) (w 0x1bc63af86f08cf7 0x11ba51fc0d9147d 0x17e44c54ae99476 0x19f436687831412)) (q (w 0x2bae03f817c9413 0x1e5a576c1590629 0x23dc2804aef80c6 0x2bce1c8846e95e3) (w 0x2bd60da81a90fb9 0x257bc96f0d29 0x66a330c6630cc2 0xd141bb466382ae)))))) (q (q (q (q (q (w 0x2bee48686c095f3 0xb4c545ca8b08f9 0x18ea57fc0ff15fb 0x131c52a4b01868e) (w 0x2c0e3918a7894ab 0x4da582c45f12e9 0x1902583c46d15ee 0xe442354b0989d2)) (q (w 0x2c3630188b09617 0xdda500c7771402 0x1c3423e4b0f8392 0x19f623687010cfa) (w 0x2102588c21b1055 0x1dbc34b4b13843e 0x1fca58ac6e10d2f 0x28e258bc7db135e))) (q (q (w 0x28e253fc4c714fe 0x22e44788b1988be 0x16cc1988ab89637 0x2ae6315862f050e) (w 0x11f258ec4451171 0x2c5409d4b1f8bfe 0xcd45384b1586d6 0x19e43bf4b218c26)) (q (w 0x19cc3bb861c8cf3 0x2c961ac86409647 0x284a4fcc9f91485 0xbdc17d832d01ea) (w 0x2c9e0ab81789427 0x1882594c42d077d 0x1ddc595c2e50bf2 0x2c72339c6730d86)))) (q (q (q (w 0x162c41a4b1d876e 0x1a6c4df82e4965b 0x254c27f49bf826e 0x2102598c47f165f) (w 0x131c4204b338c26 0xd4c3204b359062 0x2caa59cc257166f 0x1baa595c77f0d92)) (q (w 0x11145974b3b8f0a 0x2cbe263886f1632 0x2cf6395873b0a61 0x296259fc06d0161) (w 0x26bc4374a5985a6 0x24dc0584b419172 0x1e6c49bc35d00e6 0x68c0d781b7162e))) (q (q (w 0x7b410589af165e 0xd7c313838f074e 0x1f8c49b87a2935f 0x24de1af81af036e) (w 0xaa43d180730169 0x24de49b8369053e 0x1b7449b81a31419 0xcd452b86cd0f0a)) (q (w 0x7b44d7886305a6 0xefc21684210852 0x2d043138055071e 0x284a366c20b074e) (w 0x291c23e493785a6 0x24dc36a872b0e2a 0x22f422f8873074e 0x117c4b98a5a8e2b))))) (q (q (q (q (w 0x25ce0d18152926f 0x5324d7c0c70299 0x2b1a509ca0b0376 0x284c3f94a4781be) (w 0x31c0d1814c958f 0x291c5638aab14fe 0x7b41058a8b01ea 0xb4c02a838f074e)) (q (w 0x20c2563c60b08be 0x54c4f98b1780e2 0x1f8c50581bb1426 0xe3c0f68ac7148e) (w 0xb4c305867100aa 0x2940398224958f 0x18bc19681970526 0x1ddc06087790f0e))) (q (q (w 0x9c3108677002a 0x250c56c814d01be 0xe9c1af8651038a 0x1543058a130c06) (w 0x2ac233bc1ed071e 0x180c53187dd01be 0x2b6652387f29563 0x82c33b8ab114b2)) (q (w 0x1543058a1305a6 0x2b6233bc1ed071e 0x284c25f86770c26 0xe3c0f68115091e) (w 0xedc169860b00aa 0x11ca33bc671158e 0x284c38287db01be 0x1dec08a876f157a)))) (q (q (q (w 0x184c52a862110c6 0xe9c0f6867710e6 0x180c3388055071e 0x31c23646778c16) (w 0x60c482814d14b3 0x20c2558c32d097e 0x1e1c3828ab1091e 0x1ddc3bd87790ede)) (q (w 0xe9c4208a550c42 0x44c1828b330c16 0x2ac653982e28e0b 0x1c12563c58b0c39) (w 0x19de3388677043e 0x1c161c784891505 0x13e256cc43d09f1 0x253c38c4b2f92a6))) (q (q (w 0x2cfa268c4d107be 0x19d4586494f80fe 0x28043bc86ed088a 0xc92500c3a71172) (w 0x5dc1338b338622 0x54a59fc0b302fa 0x2b60568b418c16 0x93c11283510c81)) (q (w 0xc94593435183da 0x2b405a807306a2 0x253c00a8b3f010a 0x191c16f81ed1416) (w 0xd4603987d6815b 0x2c414582691671 0x2b4134c351016a 0xd460d781a303da)))))))) (q (q (q (q (q (q (q (w 0x5240ab80710029 0x2a2c07a8199164f 0xd64112879b05a6 0x282c1d3820b0522) (w 0x2ce60f6838f00aa 0x3d40898afd0f35 0xd443c98b39033e 0x10a4210842d096e)) (q (w 0xefc1f683e107d6 0x1541c783a70416 0x190c500845f09ea 0xd460db81af0346) (w 0x2caa57ec2930149 0x66259cc7090e56 0x253c00a893502ae 0x24d62148421085a))) (q (q (w 0x19c433b854d06a1 0x24d61c7893486a3 0x117c52d80df1671 0x1541c780ac9673) (w 0x9a421684210852 0x10b425b81c31672 0xf841f584290842 0xe3c0f683bf07da)) (q (w 0x280427a854d00aa 0x2b633886770c86 0xcb43d382a906cd 0x1cac37286410c06) (w 0x111457285010e52 0x1cac372836a84d3 0x9a259fc5010e52 0x234a134c54d074e)))) (q (q (q (w 0x11ac1cb8b438c06 0x140439187790e06 0x10a413487ab088e 0x2b402a838f077e) (w 0x190c500845f06a2 0x180c53140ad8cee 0x1c8c3bc870308d6 0x2214222845f0a02)) (q (w 0xd46527847c84d3 0x282c59342ff85fe 0x304305814c8e07 0x3d40cc870302ca) (w 0x217411282d305fe 0x2c44320832d06b2 0x68c1df83eb085a 0x7b41058b3704d2))) (q (q (w 0x153402a838f074e 0x2b43388a0108be 0x2b633b86430c8e 0x1c843c2870d14dd) (w 0x2a0c056426989f2 0x2ca2056c055071e 0x26da17fc055071e 0x19dc0568a018932)) (q (w 0x6bc53d40ad8ce2 0x284c25f87d90cef 0xe3c0f68115091e 0x181442d861300aa) (w 0x180c5604a0b8932 0x280442d86131416 0x2b43388605074e 0x284e0e180b49417))))) (q (q (q (q (w 0x293e056821b104d 0x1f643cc8935077d 0x7b40d181af036e 0x216a49ac055071e) (w 0x2c1425f8a550c82 0x2a0e42583a7126a 0x1c0e4cd81bb0e05 0x1ca439586e506cd)) (q (w 0x1ca6154844b0a02 0x1cc120826f015d 0x1ca43cc81c30576 0xd6412b822505fe) (w 0x12fc5418b37065a 0x215c5278935160a 0x7b452a885b0c86 0x21542a68055074e))) (q (q (w 0x282c425854b0ce2 0x131c388426f815a 0x194442d88570c26 0x117c13788450c8e) (w 0x282c05683a71096 0x9be18e8ad6815b 0xcaa056c6050159 0x212a17fc3270492)) (q (w 0x8941d38a550d9a 0x2b92193c05503da 0x23c438a832b8346 0x82c193885b11ae) (w 0x10b421484f5074e 0xc9e02a838f077e 0xc9c4448a5510f1 0x19d44584327874e)))) (q (q (q (w 0x1c3c58d8b19163a 0x18843bb87790dda 0x2b3a366c3a70c26 0x1b3442d87f301be) (w 0x1c461d383190d9b 0x29ea366c3a70d99 0x1c562638613035a 0x1c4412b83210d99)) (q (w 0x2a4c1c0471187da 0xc9c38886cd03a2 0x10a421086391502 0x12641df83ed07c2) (w 0x89430286110c06 0x152c02a838f03da 0xc9e05686710a9a 0x12641d38a551061))) (q (q (w 0x10a431c86cd9082 0x87c3088499077e 0x15342a58055071e 0x1842388c0ad0ce2) (w 0x86c148863b0d9a 0x19c40568711064e 0x1842056c54b0a9a 0x19c646583278936)) (q (w 0x19c41c784831509 0x117c57f448380aa 0xda434782fc8ce3 0x1b3627186388d1f) (w 0x184424a86711179 0x232c43989a1074e 0x120c535820b0fa6 0x2c4c2a5854d015a)))))) (q (q (q (q (q (w 0x17dc237448394d6 0x1dec384854b8c3e 0x1b14364876f0e56 0x162c06c890b072e) (w 0x87c439860311ae 0x232c32788f11082 0x1892338c483015a 0x1b16362876f0ef6)) (q (w 0x27c445e845f1515 0x54c0a6807101ea 0x31c06f87f303a6 0x21cc16986c505ca) (w 0x235c2c58841043e 0x19c43e9849b0c06 0xe3c1d381ed0416 0x2b4465864f11e2))) (q (q (w 0x11aa338c9a10906 0x1b161cb86251536 0x69c1b547118b16 0x1c0c52387e48eef) (w 0x82c1698a8b01ea 0x1cca381c45f03da 0x10b438149358f0a 0x26dc45783bf0852)) (q (w 0x219402a838f074e 0x21343058833043e 0x120c33886450c0a 0x13bc45743bf815a) (w 0xbec19680ff0c82 0x1b0c3bc86cf1486 0xb4c1df87c51216 0x87c4328605109a)))) (q (q (q (w 0x120c33886451066 0xefe056854d0416 0x24b2241c1130609 0x17aa338c0df155e) (w 0x176a202c5f1080a 0x122c42546c393d2 0x11f42fd853e8e07 0xdec159826e9343)) (q (w 0x35449649e986fe 0xe0415f834093e3 0x11241eb4a0b86f6 0x29ae2d3862a949f) (w 0x1e223c1c9350f05 0x15a42aa4a838ede 0xa3c13382ce950b 0xf62549c37f06f6))) (q (q (w 0x27f439b4ac19476 0xca2567c61f13fb 0x122a56bc37f03b2 0x4842484aff89a6) (w 0x23f44a4846c960b 0xc6419082569623 0x2c6e271863c9627 0x150430f89950e7d)) (q (w 0x18824cac5190b16 0x2c763098ad195a2 0x2c9e2a2896508f9 0x2c724bec0f512f9) (w 0x7641c04b2981aa 0x14c02a8306968b 0x2d2621585ca968f 0x268a5a5cae707a9))))) (q (q (q (q (w 0xf525a6c5af0b62 0x1dbc3ad490f921e 0x2d3e02381508eb7 0x265630985a71329) (w 0x19f622f83ad0cf9 0x176a5a8c9e30a59 0xad41bf4b539212 0xe041a18b1296ab)) (q (w 0x17d429f4b5786fe 0x2d6e54d862296b3 0x1dbc39b4b5d88e2 0x2d7e4e1852a8e6f) (w 0x2502541ca830e85 0x2d861bd83810582 0x27d23a2c75f0e89 0x136428a4b638236))) (q (q (w 0x12cc2884b65889a 0x25242354b6789a6 0x2dae2d2863896d3 0x2cf62c58b3d0e11) (w 0x1ce25b6c0f5060d 0x9c0a647398ebe 0x15b43084b6f82a2 0x1bba5b9c64f16e3)) (q (w 0xa2c1bf46ef8eb6 0x1d6e18e826f1282 0xdec1c082bf1281 0xacc04d829c96eb) (w 0xc74137875b1282 0xcf412b429d96ea 0x2dde1a383028eb7 0x9e013802905d9)))) (q (q (q (w 0x1c325bcc3ad1171 0xe5c23e852f126a 0x1552386c519075a 0x24e42ef49358092) (w 0x1e1c3164b7b8c3a 0x2dfe22483d896fb 0xc1a337c66f0001 0x1d042a04b818446)) (q (w 0x2e1604b80b49707 0xc1a4e6c3571399 0xf5a5c3c3050522 0x11242d385dd0dde) (w 0x2e2e28c85409713 0xf525c6c4db091d 0xcb41804ae995d2 0x1ba43734b8f8416))) (q (q (w 0xc04149819e8dcf 0x11242ef429386aa 0x2e4e4e683049723 0x150a5cac459016d) (w 0xc125cbc3ad0a32 0xeb41ea4b99868e 0x169c1d68b269737 0x7344a0837e964f)) (q (w 0x1cfc59d83d4973b 0x11ba39fcb97072e 0x1dbc3a14b3b967a 0x1dbe1778b628e87) (w 0x2cf6122824f0651 0xc02588c45f1621 0x19e43124b9f868a 0x281447d46798e12))))))) (q (q (q (q (q (q (w 0x2e861d384908e13 0xbe45d1c32d0c79 0x44c4b64ba58bf2 0x256e4ad863c974f) (w 0xe025d4c5b9166e 0x18f25d5c31d0582 0x24825d6c25706a6 0x13457e49218866)) (q (w 0x17362c385cc95fb 0xef22e4c5870b91 0xe3c1e043bd871e 0xe8e1c683a28783) (w 0x8921c6c38d0749 0x7b4114422583da 0x89e0f682268453 0x16821d2c5870b95))) (q (q (w 0x7ac10445a18b0a 0x172e2c389ec8413 0x16624f6c5871691 0x79410945998afa) (w 0x8560f282148427 0x7d216ec1e705b9 0x15fc2da41f583c6 0x16de2bf85b68b6b)) (q (w 0x146a2d9c57f0b65 0x78c0fb451b8b02 0x26ce09189b283ef 0x253a4fbc82513ed) (w 0x157c5cb494f839e 0x25f607f897c9693 0x2dd25cbc0df154d 0x15744ca4b758392)))) (q (q (q (w 0x2c9e2b08b26932b 0xa725a6c57f1699 0x15845c4429d8392 0x247e0f1891e9713) (w 0x2336c66d0001 0x19ac00046658cca 0x2f634480bc8003 0xb72121c6b10485)) (q (w 0x1b6418642dd8d7e 0x19ae37a83de861b 0xf7a344c6f707bd 0x1bf41ef46b18df6) (w 0xffe37f83fe87bf 0x146a35fc72f0a35 0x1d9c300451b8e62 0x1bd63b586008db3))) (q (q (w 0xc32300c7690c01 0x1de41ff430d8f0a 0x1b663bc86d887ff 0x1a6a343c75f0d0d) (w 0x1ba4350469b8e56 0x2f637480bc8d43 0x90a346c7710d19 0x1dc433542438ee2)) (q (w 0x19963b986648cd7 0x1a9a344c7730d11 0x1db435546a78eda 0xb763b682dc8d57) (w 0x235fc76d0d7d 0x1c7433640018ea6 0x1ac638e86b08cdb 0x52357c6db0d5d))))) (q (q (q (q (w 0xfa400a46db9142 0x1ba644f801487d3 0x521c1c3830029 0xf8c00a438f871e) (w 0xfbe1f7801487c7 0x5237bc82f0029 0x21dc00a46fb912a 0x1bfe45680148dfb)) (q (w 0x5238ec8a50029 0x218400a472b911a 0x1cc644c80148e5f 0x523a9c7c10029) (w 0x212400a475f9122 0x1da63d080148ecf 0xfca00ac7e10029 0x241f940138026))) (q (q (w 0x3e00783f28013 0x1ba21f9c8190db5 0x20141c146db902e 0x146e0f4851a8707) (w 0x1bda35fc1e90d7d 0x204437d46e98fee 0x1bee40086fc8def 0x1c7237ec8250dfd)) (q (w 0x202439546ff903a 0x1cae3fe872e8e3b 0x1d4a397c8150e61 0x20343af47318f6a) (w 0x1d7e3fd87668ea7 0x523b3c7950ed1 0x157c38640158faa 0xb5c16a8a2c8e1b)))) (q (q (q (w 0x3c00988a885ab 0x22a216bc8e90012 0x15523b4c117021a 0x1b5c17c476b843e) (w 0x162c5c8476d8f1e 0xeb442847718552 0x1ec22083fe8ee7 0x21421ffc595072a)) (q (w 0x235a3bcc8570b4e 0x245c3124785872e 0x1e563b8858b0eb2 0x1e8608b810d0dd1) (w 0x1d7a3e0c92711f9 0x15423f0c117021a 0x15cc2dc8819843e 0x21261a5837e905f))) (q (q (w 0x1d6a430c9cf05c5 0xe041bd82b3057e 0x118c2308a2a8eb7 0x223606a847290ef) (w 0x11ca448c0d513a5 0x226609e889595ee 0x28541ec489f81aa 0xbb40f7852e9143)) (q (w 0x11cc23580c70bf6 0x22b625f8492914b 0x26f44b789d105c9 0x27465648aa6939f) (w 0x95a50ac1270609 0x199a15fc2bf0566 0x130c4f24a2b81ee 0x10ec22183de93cb)))))) (q (q (q (q (q (w 0x2a9e25f8638945b 0x47c0624ac98b4a 0x3a45d7c1571723 0x23a415f87ac9763) (w 0x43484bb39042 0x255427d41098212 0x279626189e5176b 0x3dc5dbc2db05f1)) (q (w 0x2eee09389d89773 0x130c27d4bbd90e2 0x2f06277863c977f 0x25bc498890508d9) (w 0x241627d87230e42 0xb5a377c6ef07b1 0x14fa5e1c4ed09ce 0x1bea5e2c5190b4e))) (q (q (w 0x2f1e004800f0026 0xdf25e4c07f016d 0x2140574bcb869a 0x14025e7c097179b) (w 0x3ec51544438886 0x224c2c5852a9457 0x187a5e8c3850716 0x2b1a5e9c57d0b06)) (q (w 0x185c3104bd58c26 0x47c09288a897af 0x9fc140862c97b3 0xe241c2846a97b7) (w 0x2f2e3258bca97bb 0x18f25efc2430d71 0xb743594be186b2 0xe7439a42dd8616)))) (q (q (q (w 0x6fc5e5430b8b2a 0x2f8e01f85429797 0xa06140827d1715 0x11b4239839d10ed) (w 0x107c29f4be597ba 0xf45f14be78836 0x2f061ac8bc097c7 0x14aa35dc6670d75)) (q (w 0x15fc3154be98a32 0x186c3174beb8b06 0xcc41b24bed8662 0x2fc656a861e97df) (w 0xf625f9c43707ad 0x3c37b4bf5888e 0x18925fbc0090026 0x16e432f4bf984be))) (q (q (w 0xc225fdc63d0c82 0x12fc2464bfd824e 0x2f1e4418bc697ff 0x18b25ffc3a717fd) (w 0x1144059461b8c36 0x192c4b04c01813a 0x1ac43a6859892c3 0x300e3aa85b28e9b)) (q (w 0x4c004800f0e39 0x28841ec4c05916e 0x288c2804a2189fe 0x2fb65f689a29447) (w 0x18f2603c46108d5 0x18ea604c64b0682 0x302e32582c10682 0x14aa1cdc39b07a9))))) (q (q (q (q (w 0xe9c24649fd93fa 0x283e5078a5e981b 0x13ea5dacbb511f5 0x184c53d4c0f882e) (w 0x304e2dc86389823 0xd6c31e4c158c86 0x30665448364982f 0x306e26484c30d61)) (q (w 0x307626484c30df1 0x13ea482c0d51209 0x13bc455497992f2 0x3086093896c983f) (w 0x9ba611c58b0bbd 0x2dd414e89e90532 0xad412b429d8392 0x18e44764c258582))) (q (q (w 0xe9c2494c278b0e 0x30ae2c587349853 0x14aa616c31f05d9 0xadc0594c2f920e) (w 0x1b7448982f89863 0x164c4a6836a9867 0x153c14a8224986b 0x25c423642258aaa)) (q (w 0x24c43164c3789f6 0x18e414c85c89873 0x25dc27d4c3b8c7a 0x30fe2d28b8a987b) (w 0x310627d89550c55 0xadc12b83530c75 0x16fc5404c438586 0x311e2e0863a988b)))) (q (q (q (w 0x31262e0835b0c75 0x1b82625c097015d 0x310c2f84c4d8e86 0xde4623826e9887) (w 0x2fd60318bf4989f 0x10dc1e8841b09fd 0xf2e1e5813a98a3 0xe561ca85950a55)) (q (w 0x2cdc15e82b104ad 0x13bc3204b378bda 0xe1c1c283d098a7 0x315e5f384fe98ab) (w 0x11aa59bc5b9166d 0xe744804c5993aa 0x316e48b896f0b2a 0xaaa607cc0f0a01))) (q (q (w 0x8a411d4bdf97be 0xccc10782f698bb 0x318610882fa98bf 0x105620c84150a7d) (w 0x15bc59b441998ae 0x315e2da8b8a966f 0x16d21e7c3cf0279 0x9405945b58ea2)) (q (w 0x85c1814751816a 0x3196272848a98c7 0x11ca633c26303e9 0x1542634c39f01ae) (w 0x31ae313854f077e 0x1c12636c42b0781 0x111427c470580a6 0x12f41f284b898df))))))))) (q (q (q (q (q (q (q (q (w 0x31c60d4891c897b 0x24a639c44709fd 0x9605980b5004a 0xc02049c1af09f5) (w 0x184c49d4c7581ea 0xa5c0524c778b4e 0xfac26b819b0332 0x31ee36c878698f3)) (q (w 0x1b0a63ec917158d 0x1ba2361c58b0c26 0x176263fc10b0222 0x18c2640c7130eba) (w 0x1bbc3b84c838f1a 0x17ec5ae46ef8892 0x1df42a54b5d8bea 0x14ac39d873913aa))) (q (q (w 0x32164ea84708a97 0x188c29585f71389 0x1e3431649c596ba 0x16e46054c87949a) (w 0x32261d68b889817 0x322e24b81151309 0x24d2646c06d08b9 0x37c3eb4935808e)) (q (w 0x1c84486847a991f 0xc1c023814e9923 0x162c4fe86249927 0x324664884fa992b) (w 0x1e1a64bc11b091d 0x326e3098c99945e 0x25bc52d85f714f5 0x54a64ec4fb0e46)))) (q (q (q (w 0x46c2484c9f80da 0x328e32186109943 0x124424784290781 0x329e0888150994b) (w 0x14fa654c0670386 0x1402655c5a90756 0xdea56ec5dd15ba 0x54a656cbab0682)) (q (w 0x3242657c14d008a 0x14fa53dca7b0bee 0x2b261d688f51592 0x26b2658c1150299) (w 0x299c3124cb38c96 0xe5c5b488f494cf 0x32de1908376996b 0x24da65cc72109f1))) (q (q (w 0x3ac3744cbb835e 0x2b42a84cbd81ca 0x29346414cbf8a9e 0x2952641c8f50b4e) (w 0x330e4208cc1875a 0x3316075806d0291 0x331e08e81230dd1 0x1722664c0e90dd1)) (q (w 0x10d42f74ccb885e 0xe5c4464ccd8b12 0x33461d6847e999f 0xd1c31e84850609) (w 0xc6415f8a9099a7 0x291652284fa99ab 0x14fa66bc569197d 0x1a9c37c4cd992ca))))) (q (q (q (q (w 0x267c2ec4cdb83ea 0x2dd666a8b74933f 0xdec31f828f1625 0x335654881bf069a) (w 0x157c4e3c397138d 0x5540b44cdd8a32 0x3386323863c99bf 0x268648689e11341)) (q (w 0x338e4d086eb07ad 0x23f2672cb5f08dd 0x2a6c4e24ce7897e 0x15742964ce988da) (w 0x3c46644ceb8a32 0x13042328c909993 0x29e448c862499db 0xdaa678c59119df))) (q (q (w 0x129c2364bf997f2 0x33ce07f847c894f 0x144267ac2d305c9 0x6a444f4cf78ca6) (w 0x225644a8136913f 0x2c8267cc0d50352 0x191443a88ab034e 0x33e4447851119ee)) (q (w 0xe140bf815b0fbe 0x12bc24780f510be 0x1c45084cf7895a 0x1c2c350816899f3) (w 0x1f7c06a81a908e6 0x1efc0aa838502b6 0x33ee24a8499111e 0x123c67b81150f7d)))) (q (q (q (w 0x24ba67bc4af19f6 0xd34670492f8932 0x33f64b78bdc99f7 0xe246798cff8e1e) (w 0x4da680c88b070e 0xcd44934d03836a 0x15dc4164d05898e 0x1114684c8a31a0f)) (q (w 0xe141c3855b07a2 0x37c0b44d0b8de2 0xd343ef8875035e 0x28e4455863d02b6) (w 0x1c2c38086a1121a 0xe1c302884717ba 0x222c25781550712 0x6bc53c4d0d99ee))) (q (q (w 0x56c43a88a30fbe 0x28e445586470c86 0x1c044b7890d0e46 0x343e1c4838717ba) (w 0xe141c48c851655 0x174c3164b2b908e 0x1dd4642c3630ba7 0x1b643b286df0f0e)) (q (w 0x184c1c5838905a6 0x32340a94d11866a 0x323632781c70a1e 0x3432689c5a519ad) (w 0x126c4478d0d9a1e 0x33dc68087bf1116 0x34344454d0f90be 0x37c5954d0d99ee)))))) (q (q (q (q (q (w 0x1442595c8470fbe 0x2cac0e980eb191a 0x223c30281610706 0x34043df8d0f1a1a) (w 0x12bc1f283eb10be 0x33ca257ccf7095a 0x24a595c389070e 0x27041724c8d898e)) (q (w 0x34062e0863e99ef 0x343631f829b033d 0x1f2687c4590a25 0x12bc4534d158d06) (w 0x28e051819e895f 0x294268bc20105d9 0xe241698d198eca 0xe1c23e4d1b8716))) (q (q (w 0x137c31f4d1d8712 0x4c00483829a3f 0xb92691c44d1a43 0x1641ea4d2593ae) (w 0x34a606f82e49a4f 0x532695c2c71359 0x114c6914d2d838a 0x28e27080a29a47)) (q (w 0x7da697c4e30c7d 0x243458c4d318d4e 0x1264235888b0e02 0x34ce1c28389070e) (w 0x1cf269ac44f0a29 0x7141bd473d8d96 0x123c21484909a6f 0x126c0ef814c9a73)))) (q (q (q (w 0x1d9436082e49a77 0x1e0e3c1852a9a7b 0x5224c2c4951309 0x35060e18d3f80e6) (w 0xe141c480df1a49 0x351653c88a29a87 0x6d443a4d478c86 0x1d926a3c6471a8e)) (q (w 0x351c31c4d4985a6 0x2f743df896f0e46 0x123c24984990856 0x18144234d4b89d6) (w 0x353e3b282d31a9b 0xe246a8cbdd0e02 0x22ac6a9c6130716 0x6242454d4b9a96))) (q (q (w 0xe243098d4e8313 0x158429f4d4f8716 0x16fc2e188a3112e 0x22ac6a3863f0b4a) (w 0x12143df81871a9e 0x27841c583870932 0x2f744b787230e02 0x223c42f88a71a96)) (q (w 0x351c0c3863e890b 0x1c8c45389b70f7e 0x351e4478bdd12de 0x10ac6a38d4f1155) (w 0x1c0424281890e0a 0x223c42f8d4b17ba 0x30cc1b24189914e 0x1c1c3788c54890b))))) (q (q (q (q (w 0x6260c4888a8e0b 0x35126a3cd4f0e01 0xf043df8c150352 0x123c24987df0932) (w 0xe842084d4582ae 0x175403b843517a2 0x18940b585010b12 0x190c43a88a3035e)) (q (w 0x93c1898bad19c2 0x1f7c25c81650492 0x1a840aa889d100a 0x1c8c38387390e16) (w 0x2f744ea877f12de 0x19d444944b9911e 0x1bc42228603070e 0x256a6a5cbdd0e0e))) (q (q (w 0x10124adc89d100a 0x14fc41685a5057a 0x353e2af838b070e 0x180c449895b1a0e) (w 0x228c3218c15112e 0x278425c81591a96 0x244478bdd0e02 0x1c8c44e8d450706)) (q (w 0x35164478bdd12de 0x16946a7855b0a7d 0x180c31f88971126 0xe2c1c38643182a) (w 0xc8415f837c9a9f 0x6cc43a879f0c8e 0x228c2228501036a 0xdf644e88051a9e)))) (q (q (q (w 0x14040da8ce110e9 0x190c4ad4d4f888a 0x5941be8d4f1146 0xdf40ac84b886fb) (w 0x61c1c187bf0012 0x3514061811502fe 0x222c44e8d471156 0x25bc391870113c2)) (q (w 0x5320bfc88f17ba 0x351c60f437d83a2 0x6244458bdd02fe 0x5fe45384af10be) (w 0x157c0c4c6031125 0x228c2b18188895f 0x12fc2578897182a 0xe1c58c88ab14de))) (q (q (w 0x2f74380890d114e 0x14fa25cc17f111e 0x305462188970b4a 0x111c451879f0c86) (w 0x12e462a8435088a 0x2c6425f88ab1a16 0x24344f086f114de 0x5fc5ee87010e0e)) (q (w 0x22744028387111e 0x348a0bfc8a70716 0x1c1423544b9913a 0x279c21a83850712) (w 0x346a382c6450936 0x1bc41ea495b8c26 0x22ac3098d509887 0x1c161c583890e0a))))))) (q (q (q (q (q (q (w 0x315624d86530c21 0x354c45586450c21 0x1c16382855b0936 0x346e3098c7b1319) (w 0x1842691c5711059 0x35243994d079a0e 0x18143018bd1108e 0x217a6a2c38b0712)) (q (w 0x1c160bf88a70e0a 0x2f42691cd23112d 0x351e449858b159e 0xe241c380ff0901) (w 0x120426e888a8903 0xe241698601149a 0x352625f86130716 0xe2c1c482d30c01))) (q (q (w 0x18144534d4f8c26 0x35444ad88469aa3 0x61c31e4d5190be 0x2caa6a9cb8d09b6) (w 0x3646a9888b12b2 0x1efc42f83850712 0x354445586450e0a 0x25626a8c8a702fe)) (q (w 0x12544458b2b01b2 0x14fa4acc3850712 0xe2c1c389e116d6 0x211c4ac8d5096d7) (w 0x5fc38287bf10be 0x5fe4538605114e 0x1c162458053091d 0x2f4439d89d517b9)))) (q (q (q (w 0x20b42ba85771146 0xee424649598ab6 0x22aa6a9c1251aa3 0x224c6a7855f16d6) (w 0x1814301860b108e 0x35565ee870113aa 0x355e38586cb1215 0xe141c480d908de)) (q (w 0x35566aa87049ab3 0xe241698d1b183d 0x35546a684bf0716 0x346e0248490983f) (w 0x46424c81c502a2 0x18146ac88469aab 0x307c43a8d550f7e 0x20b260fc17f10be))) (q (q (w 0x35661dd85550442 0x12426adc3bb0aa9 0xeec2aa8051092a 0x307c6ac88969abb) (w 0x14424acc17f12b2 0x24242ec4c1f83a6 0x19e45ee49098a56 0x305445181890b16)) (q (w 0xe1c67f8a6e8313 0x222c0c484bf1ab3 0x184c6a2418992b2 0x14426a2c6110ab6) (w 0x31646a74d5f8382 0x6244558605108e 0x62642f83850712 0xe141c480d908dd))))) (q (q (q (q (w 0x158c39c8bd098b3 0x16e45ee88a30e0e 0x353e3018c6b1126 0x158c1e88ae717a1) (w 0x35861c283871126 0x25bc62ccc591a99 0x1efc6b1cb2b0e1e 0x24fa6b2c88f0936)) (q (w 0x1efc07a882d00d6 0x1c044868b2b1a3a 0x222c6b2888f17ba 0x347642f895902fe) (w 0x228c16480971425 0x10d422384450f3e 0x27845644a1380d6 0x284c25783d10dd6))) (q (q (w 0x2cac51c87bf1156 0xe2c1c28389070e 0x228c16485f09427 0x111c22285a50f3e) (w 0xe1c1e8853f086a 0x12be257838b070a 0x1c4c37887451a16 0x222c0bf882d1426)) (q (w 0x62444b885f12b2 0x131c4c6417f9a3a 0x194445588750f3f 0x22ac51c8a1b0c86) (w 0x284e1c483870c86 0x11141e88cfd0dd9 0x228c1c283870ac2 0x225c68e817f1426)))) (q (q (q (w 0x217c4ac888b0312 0x626035823e82ff 0x1b624acc94106ed 0x4440a44b2b85a6) (w 0x5fe0bf88a699fb 0x12e2685c4e30a25 0x39c06244b9801e 0x3c6904d1d821e)) (q (w 0x8e4148837e9a43 0x113444e84b89acb 0x227644e8d208973 0x1682690c1191aa1) (w 0x136444e45a184ee 0x2bec1724d5189a6 0x108c212863e9acf 0x35ae6a187de9ad3))) (q (q (w 0xb4c6a14d6d896a 0x12d43ef8605108e 0x35be0e385169a87 0x22ac4518d1110e9) (w 0x21d6322864f0ca6 0x350c30288471ade 0x222c67f84809a87 0x12fc6a488ab09b6)) (q (w 0x21d46b6850d10be 0x229c6a187bf05a6 0x12064538d4d10be 0x12fc6a88a6f1115) (w 0xe1c5e288ab16d6 0x348c44989e1121a 0x156c24088a70c06 0xb4c19a82f88903)))))) (q (q (q (q (q (w 0x33fe2598d6a96d7 0x120645384810c21 0x224a6a1c611114d 0x35263018bd10aba) (w 0x354615484490bb9 0x12043998d49114d 0x12064538d431a46 0x228a4adc95b1155)) (q (w 0x120645384811a0e 0x120443ac8751a99 0x33fa240c8a710be 0x181442384b105a6) (w 0x135c453817f10be 0x351431c88aa82ff 0x108c21288a310ea 0x217c0bf889d0972))) (q (q (w 0x18420bfc481114e 0x15d46b044b98aee 0x228c21a88a70c22 0x20b4240817f08a6) (w 0x22762b18d4690eb 0x22ac30986031126 0x114c45188750c8a 0x5fe453848102fe)) (q (w 0x217c24a8d631115 0x229c0bf849b0f7e 0x7bc4de82e282ff 0x5fc6a5888e8903) (w 0x255e4ab863090eb 0x34224adc64312b5 0x256c4234cff90ea 0x21d4451885f0c0a)))) (q (q (q (w 0x225a4adccff0c22 0x353c4f086f1095e 0x2f7445587010e0e 0x20b42bb8d59098e) (w 0x228c24c888b1426 0x256c0bf888f10ea 0x21c05b417f90be 0x242c42f44af88ae)) (q (w 0x1efc62c870b0d96 0x9020bfcd4d02fe 0x30bc387485f83de 0x226c4018bde90eb) (w 0x226e0f785329007 0x122a4adc1af06c9 0x5fc4534a138782 0x2f7e273848e82ff))) (q (q (w 0x229a62cc21f0479 0x45c6494cff8c06 0x341e19683629927 0x3582691c21f060d) (w 0x25a26a1ccff088a 0x351645580f50416 0x1b625eec70117b9 0x35142a14d4785c2)) (q (w 0x24344f08a3908fa 0xe2c1c4838717ba 0x22aa51cc55f02fe 0xe1c308864314aa) (w 0x22aa5eec8970ada 0x15b45ee8d331a9e 0x228c4538a39112e 0x225e67f88931a86))))) (q (q (q (q (w 0xf0251cc11b0609 0x12442148b47015a 0x5fc24c811b091e 0xc1c44b888b114e) (w 0x225c445817f0236 0xe141c4846e912f 0x156c5e88d0897bb 0x5340e987de97a3)) (q (w 0x126c5ee80c701be 0x74c693815297bb 0x11c2684c385070e 0x34ce1c2838901be) (w 0x34cc3ef80eb1a11 0x2f7408b810d0706 0x2f4439d86f313aa 0x225c447849b0ab6))) (q (q (w 0x18144238cff02fe 0x22ac309889c97a3 0x184432786451146 0x33fc449849b17a2) (w 0x224e4538897111e 0x328244bc1c70299 0x68c0a8489d8092 0x2f760e9814897a3)) (q (w 0xc52650c4db0c71 0x11346224cff82be 0xbea622c64907c2 0xd4c5764d099252) (w 0xadc12b831b1a67 0x25c4c74d438586 0xa3c1d2498f8776 0x266615689989a8b)))) (q (q (q (w 0x352610d82b1047d 0x268a2abc5b90aad 0x24726a5c3390676 0xa14109491d8c26) (w 0x31026a6c53f0a86 0x15846554d4f8c26 0x33c070866e9957 0x3c00987309ab3)) (q (w 0x5926b0c7cd0012 0xc3c12b4d638626 0x35b608983009ad7 0x66216ac2d505c9) (w 0x12740a64d639ac6 0x7ec15d823a9adf 0x15ac3b54d7180de 0x34c669886b29ae7))) (q (q (w 0x17226bac2630c49 0xb8a14dc29b0866 0x172648b89bd1aea 0x35d6122824f0649) (w 0x35de0f181e705c5 0x54a539c7f914e6 0x30f43644d79838e 0x117c3864c3d9aee)) (q (w 0x2d244b2847e8e1b 0x87c1814d7b875a 0x288e2228a229afb 0x1c3a6bfc34318c5) (w 0xeb42a14d8195b6 0x120a6c1c1e903ca 0xe5c2974d85865a 0x4a609489a49b0f)))))))) (q (q (q (q (q (q (q (w 0x361a627c64b189d 0x207a6c4c1e903c6 0x261c23d4d8b8c0a 0x263e034898e930f) (w 0x1fd26c6c903101d 0x12fc5354d8f8aee 0x1b643878cf29b23 0x36560ef837e9b27)) (q (w 0x204c2c58b511b05 0x15d42b8881b101e 0x78c2ad87f50aee 0x131c5354b5183d2) (w 0x131c3154d838c26 0x111c2804d978c26 0x25660e289589b33 0x2eac137834116a9))) (q (q (w 0xd1c4f74b55995a 0x15442158a68995b 0x36762d285d89b37 0x367e6c58d770ff1) (w 0x36360f186031b19 0x208c6d0c5b918d5 0x1d945a486131026 0x203c54b870113c2)) (q (w 0x7a40f381e50c06 0x7966c6881b08be 0x7920f4c32d1635 0x366a0f2c81f16a2) (w 0x204e10f8d730ad6 0x29ca5a8c56d1b41 0x30f44054a739b16 0xcb431e84bf09b6)))) (q (q (q (w 0x1fe40f2880714e6 0x12543084a739b16 0x36360f28807187b 0x29cc0da8a010f65) (w 0x7944038d8d1016 0x297a405cd8f0c86 0x35dc3658a738f02 0x202c4118d8b0ff2)) (q (w 0x3644c18a949017 0x180c24c880f0f66 0x78c0f385770c22 0x7944038d8b0ff2) (w 0x1fd440587ff0ca2 0x206c2b18d8883c7 0x1ce4301880f03c6 0x54a0f1cd9f0d8e))) (q (q (w 0x78c40f41e580e2 0x17cc21285cc83c7 0x2a0c53541e78bd6 0x173644987be884b) (w 0x146a35fc38b0d7d 0x103c2d0438b8716 0x146e092898e881f 0x2f122d0c56f1a91)) (q (w 0x158c3b846c78aba 0x1ece0058ca48ee3 0x29c23dfc3ed1889 0x192c5aa47f5835e) (w 0x1ffe1568d648ff3 0x30d2403c1a91121 0x158c377480b854e 0x203e0d489048ddf))))) (q (q (q (q (w 0x11ba40dc4c71905 0x1c3c564481f9a8e 0x137c31c48238e82 0xe2c3b248918b86) (w 0xeb408082f30cde 0x11e423d88fb075e 0xbbc0bf890d1262 0xe5c1cc8a5103c6)) (q (w 0x2abc23542f388be 0xb9a179c45f05e6 0x2b04235489383e6 0x260e22f8397120b) (w 0xbaa4c7c6491a1d 0x24346844a719382 0x3e423e4ac99226 0x2d561d6846788ce))) (q (q (w 0x2f16173873d0a5d 0x19f261ac5750471 0x17fc5684c4581fe 0x200c35d4ad18bf2) (w 0x150235dc1e30556 0x162c53348039482 0x14fa641c4451483 0x343e28c8d09875a)) (q (w 0x8f25fbc8d117ed 0x3ca6a3c06b043a 0x133a6a4c00b0006 0x11f238cc6890e32) (w 0xb6c17d4d65875a 0x2afc2354d778202 0x16da55fc91712de 0x1a2c0714d89850a)))) (q (q (q (w 0x327a071c1e30cc2 0x39c0a6468b81de 0x3d46bd4c9f821e 0x111422387aa9af7) (w 0x36362e286409b17 0x363e088810b0ea5 0x281a6cfc58b18ed 0x4c3b34da185a6)) (q (w 0x1ea63d4800f0012 0x254e27c895311f9 0x3fc080810301c5 0x114c25a85129b47) (w 0x9f414285dc9b4b 0x36a61a68b1a9b4f 0xb4c619cc3306c5 0x9cc6b54dab866a))) (q (q (w 0x266c0bb8179052e 0xf408342978336 0x1232083c2f905ee 0xd8a6b5c0450092) (w 0x226d6c7810dce 0x2ae26d7c455089e 0x78c5a64ab983c6 0x19860f18660969b)) (q (w 0x1992000c1e30001 0x78c43b466583c6 0x19be0f1866e90ef 0x19b2333c1e30ccd) (w 0x78c35a466d83c6 0x1ade0f186b68d6b 0x90a359c1e30d65 0x78c5f2424383c6)))))) (q (q (q (q (q (w 0x4260f1810897cb 0x268a5f6c1e317d9 0x78c16e49a383c6 0x28ae0f18a2a85bb) (w 0xb526a5c1e31a95 0x78c6ac42d583c6 0x78e0f18d309ab3 0x22a2698c4350be5)) (q (w 0x15d44664db181ca 0x3ac4544db38ae2 0x1ab410a4db581ca 0x19b435a4db78cda) (w 0x36ee35281f69b73 0x36f610f856b0aa1 0xf7a6dfc073046d 0x198433f4dc19ab2))) (q (q (w 0x370e03981508cff 0x1aac1094dc5839e 0x37143d642138d66 0x17726e3c7f10fa2) (w 0x130461b4dc9888a 0x22a403581509b97 0x271a6e6ccf90ed2 0x3c3a949c78a32)) (q (w 0x373e46280130012 0xf426e8c66f07bd 0x2d126e9c4370752 0x148c5ae4b459626) (w 0x1b2c3b28dd585d2 0x11c6238870b0e02 0x123a6eac5fd1ba9 0xa411c4dd78242)))) (q (q (q (w 0x9d40be4dd9847e 0x7b4554427784ee 0x2d2c2954aa98aa6 0x4646b5814a9697) (w 0xb94010891e9ad7 0x35641c5491f85c6 0x4121c5c3ad075e 0x8846ad41058cca)) (q (w 0x38e05d80e29ab7 0x376e26284c10df1 0x20ea6eec3931ba1 0x3fc17c4ddf8ae2) (w 0xd144364de185a6 0xcb438586d71bc2 0x379630188d09bc7 0x3646f1846f072e))) (q (q (w 0xfb41f3849b1ac2 0x32fa6f1c45f07e2 0x22da6f3c5871bbe 0x379c46284951bc6) (w 0x18426f1c60510aa 0x378e1b78de31bbe 0x379e47282c71075 0x348a6f4c34d11d9)) (q (w 0x1245344deb8236 0x37b629988d08093 0x153a6f7c5670aa1 0x1562c3855100aa) (w 0xc1a6f1cde311d1 0x131c1794df18236 0x25bc54b42f38c26 0x54405f81529be7))))) (q (q (q (q (w 0x152e2c5854a9beb 0x22dc22f881b1bd1 0xf9c24d84991b9e 0x37de19683f107da) (w 0x1b0a6fcc6131249 0xa7c6f486c38b4e 0x379c6f188db065a 0x37a42ae8de69bd3)) (q (w 0x23a46f28de311b6 0x303660685449bc7 0x23b26f3c5931345 0x191c31d4de98c76) (w 0x161c6f188e91bf7 0x37f61d683d09bc7 0x245c3018bd517ed 0x158422485dd0eb2))) (q (q (w 0x169c1f883ed07ce 0xb143d4829f11d2 0x23941f383f107da 0x378c476883b058e) (w 0x378c6ef88da9bc7 0x23143298c3c9bff 0x153c02a8cbf14d2 0x236c1f685871bfe)) (q (w 0x33ca6f1c8e91bc6 0x373a6ffc2fb0bfe 0x522700cc55197e 0x1445a74e0381d6) (w 0x290c63e86ce969f 0x1814472861310aa 0x46c0a84e0591a2 0x14c027835c9c0f)))) (q (q (q (w 0xe441cb8dec9c13 0x32fc4744ded8b0a 0x15c44744e0b8b0e 0x231441d8e0b1c1b) (w 0x383e706883a9c17 0x23b240cc5871031 0x161c19683350c82 0x384e24a8a689c23)) (q (w 0x384c5b986031c09 0x1542a788ed0416 0x23a42b88c6b0aa2 0x220c1f685871c22) (w 0x156705883b1bc6 0x38164368e0d1031 0x28a202ac83b00aa 0x181442a861305a6))) (q (q (w 0x82c47483bf066a 0x220c2c38e0f0aa2 0x381402a84bf1bc6 0x383c2a940559076) (w 0x8c42a74e058b0e 0x15441d85871c0a 0x38162fa8d0880ab 0x7d2705c60711a1)) (q (w 0x4540a44e0d8042 0x38462c38ca09c1f 0x68c0c7c18f02f1 0x12dc4e884fb018e) (w 0x1fb427a83f107ce 0x1b944bb84bf0126 0x2154192832d06c6 0x92c302863b0c72))))))) (q (q (q (q (q (q (w 0x220c14f82550b0e 0x111456f43259bc6 0x2154705855d0b16 0x236c14f8669036a) (w 0x190c472888300aa 0x38564748de3064a 0x378c441829f167d 0x382e4818e0a9c2f)) (q (w 0x21544e880c71681 0x111470b81a31c16 0x1f34039823d03de 0x190c47282d11c2a) (w 0x378c128824b064a 0x1914366432591d2 0x23a42c38325118a 0x5ec0168178864b))) (q (q (w 0x181433488548d9b 0x25ee4bd83629683 0x23a2361c55d0d85 0x245c52f4e0b9682) (w 0xcd41b186df1c2b 0x386608983069c2f 0x220c70dc29f1c2d 0x7fc11e4e1d9bc6)) (q (w 0x38744364e1f80e2 0x23b470587cd1c32 0xc0c4364325864a 0x284a705c32d066a) (w 0xcb463a4a138e0a 0xc96192883a98eb 0xfca70ec1b506d1 0x1fb40a4894f01ca)))) (q (q (q (w 0x15c0da81af0f9a 0x28040c98195077a 0x220c0d181b50f9a 0x18e431d823500aa) (w 0x9446f182d10b0e 0xf9c2bb845b0496 0xc9441d88e909ea 0x1d74611419387da)) (q (w 0x11140c984ff0e4e 0x234431c88e5097e 0x20ec47485750aee 0xc942ad829f0b0e) (w 0x15d42c588d08327 0xa7c22288e915be 0x179c16688e50ab6 0x378c12583250326))) (q (q (w 0x33e41f9419584a2 0x35021f9cdf51952 0x266a56fc0e50216 0x5240b881970c6e) (w 0x18de04b81110162 0x1fb41f9860f0cbd 0x68c0da81af0f9a 0x8d40ca84f51106)) (q (w 0x92c12882d1059a 0x378c19281930bce 0x231432288e88327 0xd6458d41958326) (w 0x19d42e88d0e859b 0x241c37887450a56 0x117c23c870f0e26 0x239428c83ad072e))))) (q (q (q (q (w 0x156c2ba857711a2 0x12fc41d805511b6 0x384445b88e90c72 0x161c0c988c5032a) (w 0xa7c3614193864a 0x15dc472857511a2 0x64c47683251076 0x21b20cac05511b6)) (q (w 0xfce196833517fa 0x23b46f18883032a 0x162c2ed41958326 0xa7c68489e10eae) (w 0x15d446885190ab6 0x20ec2bb88e50b4e 0x236c0c988ed064a 0x49c249419380aa))) (q (q (w 0x179e08a848c864b 0x23a40c98195116d 0x2d3c08d82288327 0x8bc113419582a2) (w 0x16ac4d146c3808e 0x308e30288e897fb 0x378c441829f06d5 0x388e3058b4e9c43)) (q (w 0x8a469487ed0376 0x1b7c4de82ef04a2 0x21540c982d300aa 0x388a3f6c8e91846) (w 0x8a43f68e210346 0x23a402a825105de 0x182c47447ed8326 0x388e07a867c9c43)))) (q (q (q (w 0x38840a98151018e 0x15436188db116e 0x38860d1819304a2 0x68c71084990329) (w 0x23a412880550d86 0x26ec18241958326 0x1b0c08d849902a2 0x21b40c9825100aa)) (q (w 0x2d22128c8e90fda 0xc141968367189a 0x65410588db053e 0x234402a8251116e) (w 0x1fb443681930c06 0x44c6f1888311d2 0x23b20cac7ed10da 0x243458c88f5154e))) (q (q (w 0xeb46f6846b0e02 0x126446288b708be 0x161c0ca86110936 0x8c4474805511b6) (w 0x1f3202ac1930456 0x308c42a80550cd2 0xcd46f440559076 0x29fa0c9c587065a)) (q (w 0x37ec1bf88ed0346 0x22dc6fb845f075a 0x315424c88db118a 0xfc41f683e71c02) (w 0x161c02a85eb11ca 0x1f320cac6110b0a 0x6560ca82319682 0x23b431c84bf04d1)))))) (q (q (q (q (q (w 0x111446d83ad1036 0x231445b8cbf08be 0x17ac472849b0932 0x18442c2858700aa) (w 0x65444181930462 0x14641cb8c948327 0x206446d81958aba 0x239430188d11076)) (q (w 0x16142c380550bd6 0x24ea0c9c19310da 0x162c2ae8251888a 0x169c309860311a2) (w 0x194c4628cbf11b6 0x23b432888e50b0e 0x2342134c1930c8e 0x22da1f3c6030e22))) (q (q (w 0x23941f3845f1402 0x22da1f3c1930c86 0x131c06381a31962 0x25dc27c89d10a02) (w 0x10d43058a5f0efe 0x64c27a865d0bda 0x9a42c2858700aa 0x181442a83e711da)) (q (w 0xbe405d891e87cf 0x2b1c10882d305ca 0x1b5c3098a57151a 0x1e1c48b878f0d96) (w 0x295a1f8c3351bf2 0x20642a8886d0416 0x82c70545858b0e 0x161446d89951bf2)))) (q (q (q (w 0x1dd449887810dae 0x19144768613158e 0x9a4441860510aa 0xf9c462864f11ca) (w 0x64e6f2883b0326 0x1ab2134cc2b0e45 0x8c21f3cd4d0cda 0x8c66ef81938326)) (q (w 0x161646885751075 0x64c47285771075 0x162c2228c768b0f 0xe5c13484f88d87) (w 0x309c25f8587088a 0x9a60c986090ab6 0x236c13486c30b0d 0x9a60c9855b0462))) (q (q (w 0xeb441186c711d9 0x23b2361c51908be 0x1b0c45b8e111bf2 0x24c44f08907065a) (w 0x162c1cb852b0e66 0x2b5c1bc46c38a32 0x1b0c02a82550496 0x181411888db0b0e)) (q (w 0x156c13488c50ca6 0x1560c985850326 0x1d0c47a85fb1a11 0x131c6cb87891432) (w 0x92e26384f88463 0x12fc6374255888a 0x1cec4bb83ed1876 0x23942c583970a56))))) (q (q (q (q (w 0x236c28c855b0aee 0x64c2ba88d10ae2 0x22dc22f882284d3 0x241c13488c51c22) (w 0x14642ad83970a56 0x23442c5857111b6 0x64c2bb88e50aea 0x184c63e874084d3)) (q (w 0x37e41cb878287db 0x2e2c45b820b07e6 0x23b42d383ed1a1e 0x220c2ad858b04d2) (w 0x14642bb88e500aa 0x15c446d857511a2 0x2b9c1e840558326 0x18544d142698a56))) (q (q (w 0x20ec304805487e7 0x25e41b540558326 0x249c494876c8327 0x161619a80ff131a) (w 0x18742c3ca9b152d 0x1b0e50e8a6a8c13 0x1e242fd87431a11 0xeb42d38a6b0d86)) (q (w 0x1db66d68ac68d87 0x11ba027c04f0781 0xd141bf4783872e 0x1fb607b81368f9b) (w 0xf64297805910bd 0x14bc633852a9033 0x13242d7862a9077 0x3641cb89ce8b5f)))) (q (q (q (w 0x217e2cb8cda90ab 0x36e2436c397180d 0x186a441c0210176 0xa1435b48b78662) (w 0x3e407e866e918b 0x234630b861e81f3 0xf0246dc61314d5 0xa9c1b148e59a46)) (q (w 0x177412f85d891db 0xec01c8dfe924f 0x106c1e8403981fe 0x16442ec4929882e) (w 0xcdc19886b492f3 0x26565ac89248663 0x35ba4ddc45f157d 0x17d42a04a1d81da))) (q (q (w 0x2afe2d38a6b154f 0x199a56bc0711c05 0xa1c2a04ae78206 0x434842838506) (w 0xac1c64001820e 0x1a461cb896a8a83 0x23a24b5c0e10ccd 0x105c2ee405580aa)) (q (w 0xed423e48e9883e 0x1e0a5a0c0f90cde 0x21b41ef4b5988be 0x82c2aa4c078cde) (w 0x309e2ec88e29847 0x4e261dc3350c59 0x117c237847d078e 0x31364b6885a878f)))))))))) (q (q (q (q (q (w 0xf7a633c3a907bd 0x132c26686131376 0xe1c07c8c669963 0x319e0f882ea870f) (w 0x336e1cc83a91ba1 0x36b655f8b8f1371 0x95a111c2230aa9 0xc1c19e834303da)) (q (w 0x1d926e8c055060a 0xf7a6efc5830b02 0x18641ef4de38726 0x37a604b80569bcb) (w 0x89a6f6c5b90a9d 0xebc66d4df7809a 0x7b41814cdb8726 0x37be2dc8dee9bff))) (q (q (w 0x2eda700c3470c79 0x1541a04bb78202 0x95e02a82568683 0x2a424a0c0551281) (w 0x1542d14a9180aa 0xc6e02a831a8b47 0x2c4a137c05504dd 0x1545404b1380aa)) (q (w 0x2d5e02a8b569503 0x2ea25b0c05516c1 0x1544e64ba980aa 0x2e7602a8b9c939b) (w 0x2e4a5d6c0551759 0x1544f44b9380aa 0x2602a800893d3 0x282a3adc0550eb5)))) (q (q (q (w 0x15415f4a0b80aa 0x3e02a800e857f 0x3022009c0550025 0x1546274c0980aa) (w 0x2cde02a8b36989f 0x309214ec0550539 0x1543fc4c2580aa 0x302e02a8c0a8ff3)) (q (w 0x33525bac05516e9 0x1544cc4cd580aa 0x350e02a8d429333 0xa5a6d7c0551b5d) (w 0x1544ac429780aa 0x2d1602a8b4492b3 0x1d9202ac0551551 0x2ec0824aa985b2))) (q (q (w 0x9bc1764e038b9a 0x2aa630b8aa89c17 0x38460e281cd0f89 0x38860e881df0fc9) (w 0x2762712c0090ebd 0xccc35a4e278226 0x24009872a9c53 0x382e0ff8e0a9c57)) (q (w 0xd022abc56f0aad 0xdfc1c08e2d863a 0x9bc1a0837a9c5f 0x38be71782ad0572) (w 0x9ba718c9491ac9 0x17045894e33842e 0x192c163863f1796 0x3c71245c1869a))))) (q (q (q (q (w 0xae41a04bcb8026 0x247a712c37b0702 0x1ac1144e358b92 0x7f42ce85329c6f) (w 0x35646f14e398ae6 0x12a45f387189bc7 0xf742674be78bea 0x26641bb43db87b6)) (q (w 0x1f9a71dc94107bb 0x4c3744e3d99aa 0x26641bf4e3f8012 0xcf44cc4e418682) (w 0x2eb2721c38106f6 0xd6c6804c499892 0x39161ad82569a03 0x4440508d63033d))) (q (q (w 0x210c06c87ba9ac7 0x35365f18d4c9c8f 0xb8a724c07f0065 0xe4c2354e4b8bf2) (w 0x247c12d83629c9b 0x3644264e4f85c6 0x14744d34e518f8a 0x392c3104e5388d6)) (q (w 0xd861b085de9c97 0xccc3568d650429 0x85617c82fb0cda 0x1ab608183af08f9) (w 0x67a72ac5190a5d 0xd6c6864e578536 0x1f3c06c88569a1b 0x1ec406f87b89cb3)))) (w 0x3643e34e5b947e 0xe5d909e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509329287318229683920247373133037572),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(18,515044718053547161499015979150),(19,103366240837765),(28,103374594950219900188172295),(36,117661570228361),(39,126457663250575),(42,71939646596761015184359593),(73,1585320401457127453),(81,8301967182757513920662),(86,1121523314164293729),(94,130869245464505973024653331),(113,163423802254450953630540414980),(124,15089828501747556081668),(130,19949268380100378662846468),(131,767606847874518221259964350482),(132,25994340335139282386731012),(148,118209782292615),(191,1491011),(196,8560081976655523029127),(199,67405731871198902352060564),(201,436900845263912992),(202,7584145509),(241,32040223829836485148057604),(242,7969754636150751002757),(243,633902075796053850299794063534),(244,140754602958911),(250,1315079681447600132),(251,1315106069726666756),(258,99517413433477),(260,1026919682631049348),(265,32038674285319895036256262),(266,3813849393540736296073494223545724861287546884),(273,1044962120432017543),(274,8560329690579020873862),(275,1035923583082487942),(276,1035927981531652230),(280,4685968447862754517079),(289,1751958533056086060),(293,1585336894333050960),(296,4501514521223411597409),(298,1585336895406874711),(299,102266259734690),(308,32644834507279763107266628),(311,869298644079460514),(315,8744747577974843482260),(320,13208337187768912715823),(321,13208337187768711503919),(329,999899734335553686),(331,4503239674595355761083128193663124),(333,131957436235919),(334,1153027619626958993),(351,869296994543485073),(358,140754602959031),(362,6247244621162274576897000062631940),(363,136354073264332),(366,262462330902642123870004674578),(377,69825498636343),(383,105565801316508),(389,229255154540621),(390,15237560078127449128986),(397,851279847053607069),(402,122060220711095),(403,1153058409375604889),(405,725141669192409158),(408,14905541226988472623148),(416,1148524020670759074),(424,1400667318371532822),(430,628940642424331266672850813070),(432,911158025053409133867278262305),(446,7969862720892540469396),(449,80273342496835),(451,262470492369517728866528059396),(453,30226798337544528532512789),(454,13691822212),(455,896305396087570564),(458,1603338648727339085),(461,12101532542244747280389),(465,15302492357),(466,1144046262788145326),(473,12618036870511105556559),(478,126458200178887),(479,1121523314164293758),(480,126457663250566),(483,103375702624076643029925908),(485,10330541511881976389654),(487,10330541510782464761876),(493,1576329145255452749),(494,58337681405932863178948768),(495,15053020595190753755202),(497,923326993851793540),(499,59485062437019034444379789088444694532),(500,932334193106534532),(502,197370860937317),(503,986377388634980484),(504,38387564200832184520990773),(505,304565289076457720656460890156),(511,1878056575118319633),(514,9445818464106941358256),(519,16108069005),(522,13208337187768711651407),(524,886471457437845056170932953120),(530,13245334269153927553118),(545,1585329197751574560),(563,1540278906014343187),(568,36875964109881635554869268),(576,229259247788082),(577,12752183449),(578,2398355982999064150038),(595,186923352809492),(599,72845344589573134576918664),(604,1153058409979510953),(606,15034196124),(616,311992929939422362203222278210),(638,12986944727088527310875),(653,1040449722765156487),(672,13691822217),(677,4169432590551519625236),(683,9408924972108949561510),(706,4685896380920317272089),(707,25569304658),(716,13429734148748914294828),(720,1085494515534733448),(721,77380144857964065150337196),(727,14093884496543895789647),(729,13503521126143398363182),(730,14462814868921438027822),(731,13503584176538181550126),(736,77077913330981369382453405),(740,229251731570733),(741,1144045712428294318),(742,548888),(745,115466435870717335912824881),(755,999917878962077849),(756,9445818464107210014801),(768,1927607717301207090),(772,67077457879122),(781,1720444884026376251),(795,5213210680428561128108210143690887),(816,1751936540138848260),(817,8191210140627708854419),(818,1769950938648330244),(819,1787965337157812228),(820,434201),(821,14352044320389790793794),(822,1823994134176776196),(823,1842008532686258180),(824,67076048199709),(825,27984830484),(826,1477242806963142726),(827,549492487161913373),(828,2793580),(829,11843318661460032880688),(830,56630687481876),(831,1193490186344906756),(835,3481873),(836,14499618272979467206722),(837,7969808679346279424133),(838,3186967),(839,19647332212727234408218646),(840,1603338648727216164),(843,3449113),(845,3514649),(846,3547417),(847,2629917),(848,3547421),(851,3252517),(853,3252519),(854,1540278906819895303),(855,3350823),(856,14942340130748496445506),(857,1783483730447679532),(858,1819512527466643500),(859,1842030525603495980),(861,2271773491464582780496249394085892),(863,218259904036963),(865,38387896287282400838008919),(866,7248584786),(867,13208440776058035019846),(869,3547445),(870,8117414157133615939717),(872,3449143),(875,3547447),(876,1878068121400131634),(877,80273342496875),(883,3547457),(884,92368775725188),(887,4169419061608480645128),(888,3481929),(889,3514697),(890,1945622115810689074),(891,1026900988382969956),(892,14610298737421724516418),(893,864771401797632064),(894,1143994578694602878),(895,1080944183911415920),(897,8191327255110284394548),(898,122060287959175),(900,572024230133874750),(902,463926292795129878),(904,7584129106),(906,572010484828708881),(908,311992929976338370547801489474),(910,963850593599782998),(916,4169401045560502517777),(917,819735405523927094),(919,1035908187637710950),(920,684627416702812184),(922,1878060425221546052),(923,3449189),(924,3481957),(926,2924853),(927,31435871794170938528153608),(929,3449191),(930,3481959),(934,2271899778577775274351287710793772),(936,7674638256168252850309),(937,1008886589873487968),(941,77378373745326065200660625),(942,3481969),(943,810728206269186100),(946,1860053722890649650),(947,657604719426961424),(948,1116993323170717828),(949,1044962120432017577),(950,4501514516272723247152),(951,118209782243481),(952,1657386792057839633),(953,1035926876180766772),(955,1441187618107924505),(956,8855473082259450224692),(961,186923755388948),(962,139653278580805),(970,508963939276038161),(975,14093884482798926438455),(976,824251101054427268),(980,981897982155816976),(985,1035946675980648595),(991,9408924972660719100111),(992,4685896380920115945494),(998,1153027619761291424),(1008,6752319063033396625460),(1014,10330424396850718212115),(1018,549492485215731741),(1020,9408924951217087725728),(1023,77379812613877415105822880),(1025,886458763938104537795170590758),(1027,436893148883689497),(1029,62126769414176),(1031,4685909895567288541209),(1033,8523427204028507168902),(1036,59157299017236131292065886924767363140),(1037,38387564200849228427837502),(1039,1032544755960121344578873106469),(1041,1030043493346199633567796617298),(1047,9408924972111030050985),(1053,881501563393400308432514744324),(1060,9445881489758954578080),(1066,229254952820761),(1071,18112881628078557490001839648753885188),(1072,2398315447853504561184),(1078,22817841243),(1082,12654952880505891864644),(1083,32039596730626465721270276),(1089,2150098843603384418180325745795078),(1094,186921540362265),(1096,1153061707843379407),(1097,11363649242107861958661),(1098,306262368525139988),(1099,1013428673683046548),(1100,306262368525123592),(1101,1062977070777794597),(1102,7969961814377993674887),(1103,436886549196644360),(1104,3837359660480470450184),(1106,107606942578448361772064836),(1108,136349240836228),(1110,118210788769887),(1115,1720444884026400827),(1122,15089936610131060293671),(1128,25502253115),(1133,1720444884228038750),(1138,7600954875310838562950),(1140,13577312602189103489072),(1142,1441214007528112173),(1146,1540287703718486098),(1147,2892057),(1148,846776247090651269),(1149,210015244501054),(1150,188022797295638),(1151,6383316631413488566420),(1152,208930027176004),(1153,7584129060),(1154,468419446592536584),(1155,3416421),(1156,279807698323500494243930701892),(1157,169328482099225),(1158,3383639),(1159,1544791851490902024),(1160,1481735960290443286),(1161,3383607),(1162,2287643992258695602198),(1163,3416445),(1164,3121505),(1165,549498534677430352),(1166,572016532814282784),(1167,762601289780493551067883257862),(1168,131401304367238),(1169,10330568524683647590420),(1170,14093884496544566927422),(1171,13577312605488242360365),(1172,1477237858758156356),(1173,1396149973036736534),(1174,22817726484),(1175,136904097587353),(1176,3383679),(1177,3137917),(1178,127558852092039),(1179,3579060207451256389661),(1180,3121521),(1181,4501514521223411597392),(1182,1387154318519672857),(1183,1013428673683046536),(1184,106115691282594),(1185,972883632652992648),(1186,13208364209916567396422),(1187,2892061),(1188,2810197),(1189,1535794549719973938),(1190,2629740),(1191,7674552683927042113669),(1192,9408708756992618053774),(1193,436900846740570134),(1194,3137889),(1195,38387453493361538668937248),(1196,7121289985950399873177),(1197,1441205211435089949),(1198,3121461),(1199,7969682573058013659200),(1200,140203907596481),(1201,140754602877121),(1202,2941271),(1203,106115690905654),(1204,140200014823574),(1205,14647012061239258005510),(1206,17114259606),(1207,3416405),(1208,2892117),(1209,972861642084778017),(1210,3579091736498885148704),(1211,3514721),(1212,13577312605488242360397),(1213,169878909075504),(1214,7084117225690567483415),(1215,210015244632158),(1216,3449173),(1217,468429892422860808),(1218,136904298913942),(1219,115465033918161135642271766),(1220,210015244632126),(1221,14093884496543291547703),(1222,1720444882952658999),(1223,77077913344508114605703313),(1224,38387453479834795660148768),(1225,7969682573058013397020),(1226,7748766872050630666602952947974206),(1227,7010469897823791005838),(1228,869296994543542434),(1229,8191061518541202309262),(1230,1387138925356941337),(1231,14130714927699797540944),(1232,124825649627337670324174870),(1233,262470492037476332793191841836),(1234,100616656568455),(1235,125356405727284),(1236,846776247359185044),(1237,12282150975),(1238,1153061705292841113),(1239,972865490711134229),(1240,855784545856962695),(1241,106115154387079),(1242,59848580340445931772117127),(1243,140202229817497),(1244,14093884491596093440062),(1245,229256362385485),(1246,3416373),(1247,1955580069388444942356),(1248,2793781),(1249,2924885),(1250,14020011941960398438420),(1251,3837386693624046321684),(1252,86321730322579),(1253,855784546259771542),(1254,1148522920622260386),(1255,229252738228244),(1256,434196),(1257,436893148883714068),(1258,3514709),(1259,169880049975316),(1260,12953510038),(1261,8892375584755768656008),(1262,725165861937872960),(1263,127554691555464),(1264,3383655),(1265,2941285),(1266,572010485097414688),(1267,9445881507353825247385),(1268,77378373754332164943773841),(1269,8560329678483520290951),(1270,1144046262788087982),(1271,9445818439365110866080),(1272,186922815430681),(1273,84122774044758),(1274,10939973686),(1275,9371635123209427206198),(1276,2398355982999265525792),(1277,549468294953017369),(1278,14056905430107817787460),(1279,2531450),(1280,140204444410009),(1281,1040449173949046870),(1282,25703694444),(1283,571992890495352870),(1284,15237582613718174720038),(1285,77380661164111952100982929),(1286,4685765758937930711072),(1287,69823350947872),(1288,7969714102104837128325),(1289,1035949974583173326),(1290,14429962423),(1291,2271904730338006202848682145497134),(1292,3449175),(1293,3137879),(1294,614085967227468738635458879638),(1295,3449161),(1296,31435650401713008196976648),(1297,4169432588350617026568),(1298,31435650401713008331194376),(1299,3137847),(1300,38387896201690914952200230),(1301,14647012062339038109700),(1302,123314603042287727034376258),(1303,3416186),(1304,2891898),(1305,67076719509536),(1306,194068164886560),(1307,169328482099236),(1308,118210252169369),(1309,2793801),(1310,1535784652907266116),(1311,98966515687445),(1312,508962289740283936),(1313,1396149973036736550),(1314,4686022487209387999264),(1315,3557179421),(1316,725161460133134404),(1317,210562987049040),(1318,3514711),(1319,12101573076290661130248),(1320,3375226),(1321,2809978),(1322,69825498636358),(1323,11437553318590417379366),(1324,22818234450),(1325,186922480082973),(1326,436900845264027680),(1327,3113087),(1328,572010484829143110),(1329,125357211033664),(1330,1585329197751713824),(1331,59380138115104),(1332,117661570228358),(1333,14093884496544566927454),(1334,1080989267109191734),(1335,188022797295686),(1336,187470289600532),(1337,3539071),(1338,2398355981899552522260),(1339,193528073035808),(1340,193521630584864),(1341,436900846740176918),(1342,9445818464106941382829),(1343,4685909891720340357152),(1344,77380144857964065150599372),(1345,3137895),(1346,1121523316177813670),(1347,9445854489604888641688),(1348,21542944876),(1349,26297162157928486757777430),(1350,208915397484589),(1351,1950076232515354632),(1352,1153027619291414685),(1353,633897844481704544924962390160),(1354,22817841172),(1355,22817841234),(1356,136901278072884),(1357,3121493),(1358,25569034260),(1359,25504153620),(1360,2531348),(1361,28253503508),(1362,1153027620231151773),(1363,13208422760010325221414),(1364,1860040527677186103),(1365,572010484829044756),(1366,1585329197751148561),(1367,2793594),(1368,2398355981899552555040),(1369,67076987723801),(1370,16711483492),(1371,8191210155471317213334),(1372,63473212966840620113051787592276123692),(1373,9482747956308877377588),(1374,125356539945014),(1375,945894393560867997995703713830),(1376,1535784652907249672),(1377,22818234436),(1378,810727104274112564),(1379,208915397484645),(1380,15237433991081509568534),(1381,12080971801),(1382,508960088770478100),(1383,23958863980),(1384,417812),(1385,67077457723412),(1386,13134635782615975370820),(1387,6235720159176139391109),(1388,193520556818509),(1389,3416132),(1390,34156213156237183216386080),(1391,761194658957254801),(1392,3837359660480604962848),(1393,2531609),(1394,508962289740202016),(1395,119989097627488584571437060),(1396,3837292100988501655560),(1397,66497856775238581375606917),(1398,104466222637213),(1399,92368640614409),(1400,154487893917728),(1401,186930197839892),(1402,864776896871931929),(1403,2793753),(1404,869298094457880736),(1405,2810165),(1406,113260906021007),(1407,1013430327178879174),(1408,1153061708312879287),(1409,228706002673696),(1410,972895730301067411),(1411,369312763308326932),(1412,140203706245310),(1413,22818627666),(1414,136903559774294),(1415,869299194305052817),(1416,51682885156884),(1417,869298643609600157),(1418,2398292919958219440136),(1419,963854442091814998),(1420,1540300898059345990),(1421,140754602959038),(1422,8523497492),(1423,1540278906014556182),(1424,69823350890528),(1425,27985395820),(1426,140203706269879),(1427,38387564200843730533793814),(1428,69824491528217),(1429,15385134050509878386741),(1430,125355600781421),(1431,188572754493520),(1432,29319919505397767626555414),(1433,864795044384964763),(1434,1144031964371361887),(1435,631422266524079377970911060130),(1436,5838905373),(1437,34155991781789252677042196),(1438,103915929854108),(1439,436893148682518560),(1440,8296352310013454361379438493581316),(1441,136905304703076),(1442,77379554359460933263442077),(1443,13356163207),(1444,1612345298226176038),(1445,32644834507279762436161544),(1446,314470321470415540720478142508),(1447,972869339471618183),(1448,140204444623079),(1449,13171484235866900856880),(1450,1540287703248216083),(1451,77378373722804218773110941),(1452,186923755429908),(1453,22885122156),(1454,59380272234516),(1455,12581165904211053658180),(1456,9445818439364976591008),(1457,968374536138596406),(1458,77380144799408473029337248),(1459,77379554476576516559077533),(1460,23019012164),(1461,11437553318590417379350),(1462,12282282007),(1463,972865490711134341),(1464,1153058409979633880),(1465,1121528813870391512),(1466,1153027618351849617),(1467,140200686051494),(1468,1080981565830127687),(1469,4501514520123631337520),(1470,1873567272162672702),(1471,12101573076290526912520),(1472,127005875159175),(1473,15348186522466875359270),(1474,7674638256168252801159),(1475,12282355862),(1476,38387564200834382403084296),(1477,13208364209916567396390),(1478,1148541614534877334),(1479,100615380787239),(1480,118207835963539),(1481,1148518521837469846),(1482,72846082459336082153635976),(1483,8187715613),(1484,140200686051478),(1485,12101532543345400250376),(1486,9445746381770133438626),(1487,106115154362518),(1488,118761685434439),(1489,140754602934335),(1490,93701196901639459355156502),(1491,17114259609),(1492,77380661380308377741394082),(1493,9445818439364506919072),(1494,9445881505701738938530),(1495,118208037290131),(1496,118209647976595),(1497,1116998822943662096),(1498,572010485298741280),(1499,1396163717401862163),(1500,1396149973036507155),(1501,14429986999),(1502,136353871831094),(1503,1585336894333083680),(1504,140754602877111),(1505,136354408882380),(1506,257522057164172478927826354196),(1507,981897982156210240),(1508,62870636594536924620849285),(1509,981897982156111924),(1510,53199119357155448965939336),(1511,53199119357155448965890183),(1512,972861642218995745),(1513,3113067),(1514,208915733028965),(1515,3113019),(1516,136353871487108),(1517,1720444884831576111),(1518,8301741982433502462088),(1519,120411020517526),(1520,140754602934455),(1521,13208337187768711176199),(1522,102762605831893550935097348),(1523,59485508699550335458728809475661725762),(1524,13134568226422474448964),(1525,210015244607582),(1526,519972560299795235629690440237428496515116),(1527,1441221704109482016),(1528,14021128836867211173956),(1529,12101532540046328512520),(1530,12101532540045589946385),(1531,1026940575633997924),(1532,1711543784623677472),(1533,77078171625947843949756606),(1534,18777597050402363529304283675741339692),(1535,972895727079120967),(1536,8892262985418631422092),(1537,15053047628335000698926),(1538,981902380337037398),(1539,6896281739058151424415086174846980),(1540,9408924967160811716770),(1541,9408924972108614082722),(1542,7261652348774667755357265938145318),(1543,193520556695584),(1544,69825498693664),(1545,1153061708514517214),(1546,1148554810352263390),(1547,140754602934447),(1548,549498532529684512),(1549,122408425186410819356295234),(1550,119688342092277903713206338),(1551,77379554490089514531528857),(1552,17114521783),(1553,127558852591655),(1554,1085473625552068770),(1555,111230030337156604477898832),(1556,122060220317767),(1557,1878063174000615492),(1558,869294244891959444),(1559,15385071003414905503812),(1560,72845455265533976401526924),(1561,2398355982999064281110),(1562,9187509969790390550692),(1563,436900846404632596),(1564,1860056473280561214),(1565,14093884496544365289527),(1566,1153058409375604951),(1567,13208945174268498190374),(1568,4686022494356415168544),(1569,1914087020935282696),(1570,463918594066161684),(1571,1153061708514181295),(1572,9445881516150320627874),(1573,6493974569610130817159),(1574,824257697922662452),(1575,77077913200375331726688418),(1576,106397573658627413702639648),(1577,140203706212542),(1578,1121523865665151129),(1579,60819442221792752143612678639035203622),(1580,8560329682331811217544),(1581,27985223757),(1582,4706088535477877643381044008779910),(1583,11437445232199360462895),(1584,11437445226701466550279),(1585,104465886994601),(1586,1148538315999994054),(1587,1387164214124453908),(1588,186923754921989),(1589,1148554810150944999),(1590,131407076188294),(1591,193521630584926),(1592,4501491996077509025817),(1593,1585320401456857105),(1594,100616454529047),(1595,4685981960860727042128),(1596,68010157747887788702957702),(1597,1724945734069534770),(1598,229256362598501),(1599,92369245626500),(1600,12654975401803033411664),(1601,62129185759264),(1602,945901049773382151199110209598),(1603,1544804499364626494),(1604,38387564200843728251920392),(1605,15101255833),(1606,12987079838376353341469),(1607,92369446150165),(1608,3579091736498884837398),(1609,972878135094837383),(1610,508963939276308548),(1611,999917878961954969),(1612,3137658),(1613,3137663),(1614,436900844458475549),(1615,7969961813278951940243),(1616,1153061708313141463),(1617,1148554810352271576),(1618,1035946675980648582),(1619,972865490711019655),(1620,118757524643975),(1621,1612350795918622799),(1622,77380661380287484403196064),(1623,972865490711117959),(1624,126045569810004671625617474),(1625,1148550409084076185),(1626,463926293265309778),(1627,7121298993149721706653),(1628,226505905651792),(1629,3579060207452061868061),(1630,756691059329900678),(1631,1121527164670107745),(1632,69825901371479),(1633,1144006671241846871),(1634,5903665252851260727429),(1635,100616589467780),(1636,815243902068105350),(1637,1080995317645303982),(1638,9445818464103182475345),(1639,186923754954777),(1640,1540287703718486038),(1641,9445881502955711504567),(1642,9445881505703013925021),(1643,1121527164602982497),(1644,12654961887705280823366),(1645,32039855025573145724076050),(1646,463926292459585556),(1647,1279107508472094740),(1648,1148554809076883646),(1649,272378244514514777173261467656),(1650,32644834507279763241467924),(1651,188031454339094),(1652,3984965149813350367252),(1653,13134590746619634556964),(1654,436899197472735254),(1655,62129655521312),(1656,62128917159968),(1657,12617964804669589348377),(1658,169328482099220),(1659,187470289715220),(1660,7969754636151019479173),(1661,140204444467393),(1662,720660062952030343),(1663,104466222637203),(1664,1153061708514443439),(1665,10330613566177009647636),(1666,103670074941846170930438166),(1667,175934678769712),(1668,13208364209916567371863),(1669,9445881507354093682848),(1670,9445881505701805949078),(1671,13208364209916567396439),(1672,4685981938318121033781),(1673,1121523316177100897),(1674,14315015698960621871108),(1675,1031427680908943508),(1676,67076786634802),(1677,972895727079465095),(1678,968373436022988947),(1679,9445881514501254799550),(1680,8191327264457945718919),(1681,127005875314838),(1682,369332556396904468),(1683,1477256001303920708),(1684,169328347856925),(1685,9445881516148374446233),(1686,972883632652992660),(1687,1153061708313141438),(1688,9445818463007429492817),(1689,140200350539933),(1690,77379554490087314904318097),(1691,1153027620231151769),(1692,118761685901462),(1693,9187491964736656031892),(1694,4501446951832146821140),(1695,6235720156976914792593),(1696,761192459732680849),(1697,77077913146324988097437841),(1698,1144046262788145329),(1699,8560113501852780404871),(1700,98966516703367),(1701,2576128490155799620174094440783916),(1702,886453928013460644046087569431),(1703,572017632325910560),(1704,13577312605488242237457),(1705,999917878962151559),(1706,1121514517668503687),(1707,187470423957529),(1708,1842008535035191302),(1709,1044962121572753543),(1710,9187523510829600923783),(1711,9445746397716005191837),(1712,981897982155882520),(1713,549711271537550547573542109319),(1714,1540287703248683030),(1715,188569801342996),(1716,1153061706366836926),(1717,67103352950413652806238343),(1718,104465886920857),(1719,74961665921310322167300244),(1720,8560068465856640852101),(1721,1040457421293019305),(1722,105565801316527),(1723,1396163716931960851),(1724,1013428673683030152),(1725,5571380636553549897766),(1726,127006345191593),(1727,106115154436265),(1728,2809924),(1729,14093884491596093464663),(1730,12282175551),(1731,1603338648727339044),(1732,13503584176538181550119),(1733,131951059804241),(1734,1148544913472209071),(1735,1008890439305035872),(1736,14094316844858177626215),(1737,302086991478316147971671343129),(1738,9445746381771072995481),(1739,1720444884026662999),(1740,193520556310545),(1741,8560329699376254730374),(1742,13577880060690827116624),(1743,4685981958661636661328),(1744,571992890495377446),(1745,215421516141055859897210675204),(1746,77380144799411770892746909),(1747,13577312602188096593959),(1748,140754602959041),(1749,4685765758938132119574),(1750,7748766888976957276835357435682910),(1751,1013429776952729733),(1752,9150292209824074612868),(1753,1121524411662123108),(1754,1116979029519540358),(1755,30830043577577798159613956),(1756,262463237744553761983627837444),(1757,1747451633954234372),(1758,1071983720276615337),(1759,6494015113553259995281),(1760,262470492037476332792856092678),(1761,7969754636150751019153),(1762,7969754634501483577489),(1763,74961370570737653635022864),(1764,13577312605488242499632),(1765,3579078225700002725908),(1766,614083548232077333611588821138),(1767,1008926177124515936),(1768,106115154411670),(1769,12101532540046865457220),(1770,11363649267397837627412),(1771,999917878961954963),(1772,1044931881915957381),(1773,119687567288493311217205314),(1774,262470492037444807593115566084),(1775,227056332455986),(1776,11437373172956055117849),(1777,262470492037444807595464499206),(1778,123315119627687931564097602),(1779,2292182188181057955849465059819566),(1780,7305658333200229924999),(1781,1040449723704877209),(1782,1148550411701772486),(1783,1148550411634647206),(1784,118209782268057),(1785,27985223762),(1786,972865490711109768),(1787,1035923583082487951),(1788,1720444884228038718),(1789,1148554810150625470),(1790,12101532543345400348740),(1791,12752183459),(1792,1153061707239137463),(1793,1992356458997481521156),(1794,13208422760010325221463),(1795,7969961814378463568008),(1796,628940642682630724100044357767),(1797,58337349301479795305119877),(1798,1315079681447600149),(1799,968361891083747464),(1800,106113677393944),(1801,9187491977934352736390),(1802,3416191),(1803,69823350890544),(1804,12282282137),(1805,97315302416439),(1806,11806353092076257017881),(1807,8560104494653659881605),(1808,869283249036984348),(1809,83020040822804),(1810,77380661164111952570761376),(1811,12953510041),(1812,122105418783589787358388268),(1813,8043708269823003770934),(1814,9408708777335999340706),(1815,77380661164108104280064160),(1816,1535784103621312534),(1817,58337644489923968843964578),(1818,1032535083741763557170052481030),(1819,69519950026403262925840521),(1820,1085493417432424617),(1821,58337607609941672504606880),(1822,633902377547830336200815443996),(1823,981897982156013702),(1824,633902376256396109910159671456),(1825,77378373745326065670439072),(1826,1148522920823586978),(1827,819754098428919829),(1828,59243416400319521383055493),(1829,208927879241764),(1830,22817685581),(1831,53175367061162517162098536425369780230),(1832,1008905282778824725),(1833,1531322836131135540),(1834,13134550211474074664996),(1835,72544367756494956485935254),(1836,1080962876816883733),(1837,98966516727829),(1838,1026919681288339477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eb26c6c35b1b19 0x71c3f24e5f9a1a 0x70c3c94e618376 0x1cc0a94e638376) (w 0x399e0dd8d6e9ccb 0x1ec2734c1bb0fad 0x14c2735c7db19e6 0x146413445318b16)) (q (w 0xc6c4d44e6d875a 0x25b24e6c357139a 0x70472d4e6f81ea 0xc641908e409ce3) (w 0x2ba720c64d1c4a 0x35cc3b94e738136 0x45c4d84e75874e 0x39407587529363))) (q (q (w 0xac415e82569cef 0x39ee0ac82569cf3 0x217273ec1c11c81 0x1ff441487db1c82) (w 0xd541a782569cff 0xf760ac83dc9d03 0x380a65bc2b9196d 0x10ac31c4e8381c2)) (q (w 0x28760dd8a1c9d0b 0x39fa743c44b0f35 0x59c432885d03b2 0x3a260ab82969cff) (w 0x380a140c28106cd 0x7c41714e03807e 0x39fe73f87da9d17 0x3d44be89670609)))) (q (q (q (w 0x74c0ee879292fb 0x36241998a429d1b 0xaf42f545b78b6e 0x38fa6c4c56f0b72) (w 0x3c7154e3f801e 0xcf619e82569c57 0x4be263812f09f5 0x19ba747c3dd02f1)) (q (w 0x3a4606580d70d5a 0x12e0ce804b0335 0x12a71dc1591c75 0x5e2025ce3b1282) (w 0xb140484e939c76 0x3a4c0ba8377081a 0x374271dce3b1282 0x3a4e17681f90226))) (q (q (w 0x3a2267ec06b19f9 0xae44a04e898216 0x3a5e69b83811d2b 0xcf274cc9991739) (w 0xe646ee433d8686 0xc6c7408c628687 0x1d4a631c8f9040a 0x19ba6eec11d0246)) (q (w 0xd0a74dc0cb01ae 0x447444385870a 0x8842b5823c9d3b 0x35cc4f68dbc9d3f) (w 0x3a8673a89a69b7b 0x31c06f8e610291 0x3a9622685129d47 0x3a9e7408ab704ad))))) (q (q (q (q (w 0xd8a1eecb1307b9 0xb1c5484bdb97b6 0x243c23c4ea98caa 0x82411c4eab875a) (w 0x1aac37c4ead9bb2 0x3ac61568b129d5f 0x744721ce4316ae 0x2d6e5ad8a5a9d67)) (q (w 0x3ad603889c91151 0x181c52f858711a9 0x225a75bc49b10b2 0x3ae675b88978226) (w 0x3aee3fd86051041 0x3af646486051099 0x4744544ebf9d72 0x3a041824ec18246))) (q (q (w 0xc6c17681f91d87 0x318c3028ec10526 0x213c4c08e529d8b 0x99c52f8c350ef6) (w 0x61c47f808b02ea 0x4743af83031d02 0x25945a44e538246 0x180c42789659aca)) (q (w 0x87c764c8511d8f 0x117c07a8e530416 0x394e42c81c11d76 0xd0c1ea8cb10dd9) (w 0x3b2407e813101f2 0x1334265845f075a 0x35c065884710b2 0x348c183820b10a2)))) (q (q (q (w 0x131c75f87b91ca6 0x12fc0e08ec508be 0x155207cc0c71d76 0xf52098c5711b36) (w 0x3543e84d9b8dda 0x396c3028ec98fe2 0x31c2638ebf01f2 0x3e62638ebd08be)) (q (w 0x216442d864517c1 0x2f8675d81c11d8a 0x22a412b80c30629 0xc6c17688f903f2) (w 0xc141818217043a 0x1f82061c8f3139a 0x1f860e9849b19f2 0x15c40988b470aa9))) (q (q (w 0x146443a8d64939b 0x126c0a648758b16 0x18140614ebf83a6 0x216422f8ec69d97) (w 0x103c0194ec790a2 0x87c7634ecd8a66 0x313418180f50416 0x3aec765885b06b2)) (q (w 0x23cc5d38ec89d8f 0x2e9c72d4ecf8c0a 0x3e47638ecf10b6 0x70476240f9818e) (w 0xc1418d818e9d8b 0x135c16b84b5170e 0x318c7628ec109c2 0x1f420c7cebb0382)))))) (q (q (q (q (q (w 0x30440d181b51ade 0x63c4648c631d82 0x3e40638ebb08ea 0x16475b814e831f) (w 0x348c46f83971d56 0x181c46a845f0226 0x3244701897498c7 0x318c6b788c90346)) (q (w 0x3b2406a80dd0226 0x117c23a818f0fe2 0x181406380f905de 0xea4603884e831f) (w 0x23f423c80fd1cea 0x1e244b789bb1432 0x35c4d588fb0f0e 0x394c75f87b90196))) (q (q (w 0x3e4063845f0c26 0x301e0c78859108e 0x1daa631c77314a9 0x29541d38c630ae2) (w 0x28947508a2098c7 0x5243cc8059036e 0x23f2510c1bb1a82 0x4be5268977025e)) (q (w 0x21646038c631099 0x117c75c4a25831e 0x11aa603ce5b018e 0x1c8c53f896f1d42) (w 0x301c4268c8d035e 0x117c0c78a250fb2 0x31c7658ece831f 0x31c2718be0944b)))) (q (q (q (w 0x2d4442b4a7f90b6 0x2b145104be190a2 0x213406381131a82 0x3d46264a2194fe) (w 0x13ec390890d11fa 0x213451087b9036a 0x3e40c78a2514fe 0x162c42b4a219d76)) (q (w 0x213c30885770d8a 0x216430186450936 0x12474f4a7f9cb6 0x35cc0fe85c314d2) (w 0x23d44d3885119ae 0x2e4c4b7890d08d6 0x13ec08987230e42 0x396c53f884d035e))) (q (q (w 0x216442d8a210fb2 0x11d407c818f144a 0x3a4a07ccebb08be 0xd147648d6d1c66) (w 0x7e47608dd0831f 0x63c18f82ed11f2 0x3aec30280c7110e 0x6fc3298e42831f)) (q (w 0x2896263884d1443 0x2aea3f0c7e11a75 0x21441968b571036 0x374469183050572) (w 0x7443f0884d0226 0x1dfc52f47e188be 0x1ee4510884d025e 0x21140638a250fc2))))) (q (q (q (q (w 0x4bc7138e5a825f 0x3aec0c78859108a 0x1da410b8e0a825f 0x221c7648b9916ee) (w 0x30e06388f30186 0x30a0c7cd7f04dd 0x6fc72140c38c0a 0x1f86422885b0c8e)) (q (w 0x1f8472d81131731 0x30c42c885b108a 0x30e75d80f9025e 0x30c07cc45f1639) (w 0xe5c03186ee825f 0x278461f86408fc3 0x11b45888701097e 0x87c46f860711aa))) (q (q (w 0x3d41ac83030416 0x4bc479896d08be 0x2a0c2a2412f8186 0x4ba40dc5a71bf2) (w 0x14645a5412f8c0a 0x29fe14d819c944b 0x214255dc08b02e9 0x215c5a886431046)) (q (w 0x188431285f50b16 0x11b44b789d50efe 0x216c22f8603109e 0x2c0a411c85901f2) (w 0x30c4114c0792de 0x184c55740c3825e 0x208e6898850825f 0x2b1a535ca6b0c56)))) (q (q (q (w 0x36046b24c3f9272 0x318e03187ac989b 0x11ba646c58714bd 0x25bc6588a4d1d22) (w 0x32c622f86cf0daa 0x3232689c1ef1205 0x4444544d6d88be 0x294c47e4d7f8216)) (q (w 0x38ea6c0c613098e 0x26a618f88f91352 0x12c15c8051046d 0x23f429884bf03de) (w 0x1c1c022890d0e72 0x2fc237812b0e02 0x23e46bf89a9018e 0x11d4410845f063e))) (q (q (w 0x16f42a8404581ea 0x33f475a8148817f 0x12cc16b453181da 0x14446d2844d1ba3) (w 0x1c444774e038a2a 0x38ce2c58ad29c17 0x387c11b82b10af1 0x363446f89650416)) (q (w 0x7fc47c80710636 0x3d428e88211afe 0x387e3248e028af3 0x394e227845505ad) (w 0x7042718e1f1c15 0x138c2bc84a11c17 0x39d6479847508be 0x95a693c6f11a4d))))))) (q (q (q (q (q (q (w 0x35b473a4d339a66 0x14c60e985309ceb 0x11d4250845f1c15 0x248a298c8f30a62) (w 0x2bde22f846f15ee 0x105c20f8c8119e5 0x14c2640c7190836 0x1402298cd6d1cea)) (q (w 0x1f440da83cb8796 0x23ba2bcc0f50af2 0x221c2e081bf008a 0x11f447e84bf0af2) (w 0x1a54410845f01ea 0xe5c56d87230e1e 0x6d41e58cf2808b 0x6dc6cc43cb81fe))) (q (q (w 0x17061e58dc70af3 0xddc5fa82c50f59 0x28741a681bf0fa2 0x1704443831f1192) (w 0x1bb43878723008a 0x12741cb8adb0d2a 0x59c23a887108be 0x3a44e440459192)) (q (w 0x30c29880448b83 0x29ba022cd6d11e6 0x304c46f83ad17ce 0x1dfc47786210c92) (w 0x162c2ca870f0e82 0x2a5c3628adb13aa 0x138c27a845f072e 0x35b4061817f11e6)))) (q (q (q (w 0xccc14088de8a63 0x130421a89a3166e 0x24c2808bd7097e 0x1c8c3a0877f1ba6) (w 0x165447786df0dda 0x2b6c4ea85890b2e 0xe5c54b86c51906 0xa060d7882108be)) (q (w 0x232250ec20f1345 0x23cc3f885310502 0x21c4022817f1ada 0x35fc4a142818186) (w 0x1eb43e880590d16 0x13dc0d681a91306 0xb1c6274b378346 0x2cdc280844511de))) (q (q (w 0x2b6c387872311fa 0x208423a849d072e 0x2cde3f8834d1192 0x1ac627c49d1285) (w 0x35bc07380ef1152 0x3d407f87d1038a 0xa044438475166e 0x35b447980450a62)) (q (w 0x2a5a022c0c310e2 0x341447e4281980e 0x38c454b4531898e 0x6cc3d64b3788be) (w 0x341652683c6980f 0x1b3c36a896f0d36 0x371e1d688de9b33 0x33f40a480711151))))) (q (q (q (q (w 0x2f3e0348bce9c17 0x2352718c28d033d 0xd0a022c0450c0e 0x42c3954e758202) (w 0x161e2c386209d23 0x3a4e0358111127d 0x15dc74fc64f0c21 0x2b5656a8ac69d43)) (q (w 0x3ad62b885c518d5 0x2b52699c31b1a65 0x1c1c4ea87390efe 0x1bda56aca970b16) (w 0x24c46fc4eb78216 0xc6c1764eb98eea 0x18140224ec581da 0x3b1e3338dda808b))) (q (q (w 0x4c2140c1af0501 0x130473a4ecb80d6 0x23d41d98d6507a2 0x39d622f86ad075a) (w 0x2a5a767c6e70ec5 0x14bc768c73b13aa 0xe5c22f85191da7 0x3b5e3ab8d509dab)) (q (w 0x364e3e786131b25 0x1b1c3a086130db1 0x8f26c9c5191b26 0x7a417c4ed98416) (w 0x8c62d3823083d3 0x3b6e432886f10d2 0x21bc43484451cd9 0x39b655e886514da)))) (q (q (q (w 0x343c1e885a50bd1 0x69c57b45e9875a 0xaec5e74af781aa 0xe601c813a979f) (w 0x3b7643f864711c1 0x379a76fc1570339 0x7743cc4de78b22 0x164063844902a6)) (q (w 0x14645a58ce504d2 0x213c22f88510ee6 0x9a642c849b134e 0x18443228c8d10b5) (w 0x215c2c582690ae2 0x117c426849b1d42 0x39d2134c84f10b2 0x15c442b8851088a))) (q (q (w 0x215a770c8590aee 0x32fc5a885a51b92 0x90414f828b0452 0x240c5f04ee3847a) (w 0x2142481c8591daa 0x3b8c10582211692 0x2b144c14ed5847a 0x3b52771c05900e6)) (q (w 0x216c42c890303de 0x3b843ae89e105e6 0x1c0448687070de2 0x5fc421845f152e) (w 0x1143dc8ee30186 0x11442787b904d2 0x215c43a885084d3 0xbf243ac5770ae2)))))) (q (q (q (q (q (w 0x3fc19a85851962 0xc6459487d89207 0xae44cc894106f6 0x240c4228653039a) (w 0x117c11e82410416 0xa3c7044cb18ff6 0x4c42aa8551047e 0x1f6410584bf0382)) (q (w 0xd7c57b89030b0a 0x210c42d817f08ea 0x2e741368380851f 0xc1044e09839a) (w 0x8ac132c2650262 0xa3c42286531c12 0x32c40f7870d10a2 0x213c3fd817f08ea))) (q (q (w 0x210c42d80ff134e 0xa3e59b88508457 0x82c14789350261 0x21d40bf84751206) (w 0x2164061884301fe 0x243c6b2428f88be 0x2c72481c8510ee6 0x8bc548490f947e)) (q (w 0x240c48789350262 0x16414788450ca6 0x1fec23a885b0456 0x210c13480ff10ea) (w 0x216442789a70186 0x3b62115c45f008a 0x1c344b2822f83de 0x21b4640428f88be)))) (q (q (q (w 0x1d5c4b7830b1592 0x162c07f845f0eb2 0xa7c68982408617 0x162c105830b0bb6) (w 0x8f4132823e90db 0x21d40bf886c84cb 0x2164061884301fe 0x1694132804508be)) (q (w 0x21445a88c6b10ae 0x3fc43a8475051e 0x269c061884304d2 0x8ac313845f109e) (w 0xa3e0228859109a 0x21b625984b50025 0x1bc21a875f1a16 0x1f643cc85d903ae))) (q (q (w 0x5fc57b87e10616 0x191431380c31086 0x162c0228859109a 0xc2c6d488448617) (w 0x215c2d281310416 0x2d4463589351122 0x191414780591206 0x3fc43a84750456)) (q (w 0x269c061884304d2 0x213422f8859109e 0xf2c422422b808a 0x191c34e890d0e46) (w 0x1844385870112de 0xbcc24f8a9710b6 0x3fc43a822b09ea 0x213c4d38269025a))))) (q (q (q (q (w 0x210c42c845f08ea 0x216430180450186 0x2d7c2354045808a 0x8ae76783688187) (w 0x2b52134c4bf19f5 0x2524356428f872e 0x1872185c45f152e 0x30c4ea85f50efe)) (q (w 0xe762ca839d08d6 0xf2e09c801d08dd 0x3a8243acc171759 0x76472148918936) (w 0x17a42c480c29207 0x1c044f083970a32 0x117c54b87070de2 0x252660988de921f))) (q (q (w 0x2c1a4b2c4b51ba1 0xe5c0614ac9834a 0x1c3c4b7881e8187 0xe5c22f8d650e1a) (w 0xb84297470d8a32 0x25bc48386d908de 0x1b3c4b7846a903f 0x2bde169833505f2)) (q (w 0xea44c68a1b14dd 0x35b4479498d899a 0x2bda5afc8d50c92 0xcdc5ed4af788be) (w 0x319c0f982d517b7 0x1e1c38586cb05d6 0x273e23789cf0dbe 0x305e2c5845f0d89)))) (q (q (q (w 0x34fa640cd7f02a1 0x1dc423787ad018e 0x260422f81d3072e 0x32c63be875d0ef6) (w 0x2d7c685cc1711dd 0x42c37f4b5f91aa 0x344e24d8ebf195e 0x39437f806b194d)) (q (w 0x39843f78cf91a26 0x305c24d84f5172e 0x305c4784ca7808a 0x4e2653cca70c26) (w 0x1a5407ec0fd00ba 0x117c1cb8855139e 0x228c47887cf0c26 0x193c32282df1cb2))) (q (q (w 0x19146538c17008a 0x3b2c13249cf8c9e 0x273e4e78b5e994f 0x3afc657810d0ded) (w 0x1f9c24d81d319f2 0xb7c06380df1cba 0x34fe09181309a27 0x3e24e6c21f1399)) (q (w 0x11432288d71a26 0x396633480449ba3 0x33f424d8cf91d6d 0x7040638e5d1d7e) (w 0x1b7c3c08c849cbb 0x1b044de86cb1262 0x2e5c3f38e5d05ca 0x374443382d3066a)))))))) (q (q (q (q (q (q (q (w 0x11432788d305be 0x2e5e32288d70c26 0x321607f8d991bc1 0x273e5af89cf172d) (w 0x2d7e4108e891c15 0x26c46a381fd1d01 0x2d7c07280eb1152 0x142428288210226)) (q (w 0x39444b4b5f83a6 0x1fc40e98b5f1b9a 0x2d7e2b986130ce2 0x19645af8e590fa1) (w 0x273c1af80450c4e 0x117c5298d648cb3 0x2d7e655834294a7 0x19025cbc5c314d1))) (q (q (w 0x1f426a3c19f0536 0x37365d38d998cd2 0x1966022865911e6 0x1afa6e8c1571151) (w 0x1b6452686f91aca 0x1b541c984cd0996 0xbe457b87c10d9e 0xcd430982d308be)) (q (w 0x14242828e888d7f 0x704410814d1c16 0x2bde06389d08f83 0x3d407f87d10f82) (w 0x291c3f888a70d7e 0x117c6264de185a6 0x8443a28b5e989b 0x2a2c38985f50c2a)))) (q (q (q (w 0xeb46b28a53189a 0x294e06782d308be 0x1b3c5afc9bd1c69 0x82c54582fb075e) (w 0x294c46f856b047a 0x229c28e845f019e 0x1c4101804505a6 0x274406c87d11afe)) (q (w 0x1f42529c0f5008a 0x313606380d90f82 0x19244778a5313a2 0x291c3f88de111e6) (w 0x3786022851d05a6 0xea426786670e35 0x117c23e88fd0d5a 0x2f5c19981e2899f))) (q (q (w 0x245c2e482f905c6 0x1c5c38786d70d96 0x12a468c471b85a6 0x11f447e84cf0716) (w 0x1b2c727438b8e36 0x40453984a98dce 0xb4c19a86bf0206 0x33c070838a899f)) (q (w 0x133c169845f13a2 0xe2e022851d114e 0x15ac2a787591b39 0x237c56d8591087e) (w 0xea41d68cdb07be 0x21c235fc8a7074e 0x27541e34a739bc2 0x1b04364890d0d36))))) (q (q (q (q (w 0x196453943c79216 0x87c0984659939e 0x346607f83c694e7 0x180c4e74d9d81b2) (w 0x44474846598cb2 0x44408586fc939f 0x1bb46e983de9bc3 0xc2c56d86151ab2)) (q (w 0x117c1ce83970b0e 0xb8c29486249c6b 0xb4c4de891715b6 0x23f40208ec69d23) (w 0x1b3c38782fb08fa 0x274406780e11d22 0x3d4089887105a6 0x19a43e888a708be))) (q (q (w 0x87c5a488de9d23 0x2b6c3a089690416 0x3b2e46a8ec7872e 0x21c4767ce3513a1) (w 0x23541ce8e911d96 0xd7c32d88a708be 0x3a4632c88c9008a 0x11f41d38ded1b8d)) (q (w 0x21c44e880e10e36 0x1f4422f80f50226 0x371e2b9851d0cd2 0x2b6c02c86ed1735) (w 0x38e40fe83910482 0x20bc5c988df057a 0x399a417c5731042 0x2e6e06387f108ea)))) (q (q (q (w 0x21c416989d1148e 0x1f447488dc7105e 0x11432f865b0cd2 0x90232dc65906be) (w 0xbe414f86cf0902 0xb4c19a80711b56 0x120643288cb0ea6 0x36ae4338c8d10e5)) (q (w 0xbcc4e88e3511ad 0x12046d5c45f1b56 0x190c08981110216 0x4b42e680450aee) (w 0x305c463448181ea 0x3b3c4374dc7917e 0x305c09685cd008a 0x1d642db89789d23))) (q (q (w 0x2d7c3aa83df0d9e 0xebc26084451ab2 0x11f447e841b075a 0x274400b80cf0e36) (w 0x234c08882d31d6e 0x4b42e68e9110ce 0x16de22f804501ea 0x197431381131b8e)) (q (w 0x196c32c835f0902 0x184c38688c08903 0x1c3645f88cb1a46 0x235c6918b3711c1) (w 0x232a386c70d1b02 0x25e622f88bf191a 0x268c68482851691 0x1d046918dd311c2)))))) (q (q (q (q (q (w 0x185c56d85970dda 0x1b142fa86130c2a 0x117c1ce8587072e 0x1dec7418aa2873b) (w 0x117c52a8a5f007e 0x4b42e6839c9547 0x1c344bc8aa311ae 0xe76096804505de)) (q (w 0x4b42e68dab0089 0x120432c839d12f2 0x1c363768674873b 0x111c0db82a9167d) (w 0x27440638d410f4e 0x1e9e0228e9111a6 0xe74321896d1b8e 0xe7632d86590902))) (q (q (w 0x11432c86690f89 0x2a8c6c04481873a 0x190c38887ce8cb3 0x117c17786590fa6) (w 0x1eea551c0450cd2 0x19a42e68aa31d9e 0x120433487c7008a 0xe7632d8045073a)) (q (w 0x3a0a240c45f1969 0x2784237847d17c6 0x1bb4375896f121a 0xe5c22283ad0cea) (w 0x34a233ac51908be 0xb4c551ca5b1382 0x34a602c8ea2996b 0xe72748c1bb15ad)))) (q (q (q (w 0x27421cec65b0c06 0x196e022806b1d46 0x8f4765c28b0451 0x12a43c74ed58482) (w 0x14c419a879f007a 0x274406782d31b42 0x24343788e748a63 0x33e273ac7010e0e)) (q (w 0x1f0276cc7e51cc2 0x77c56b89b31b62 0x184c08986710fe2 0x2324443864d11e6) (w 0x3943ee49b3808a 0x1ac6d8c6710df6 0x71c49f889716de 0x126c32288890c26))) (q (q (w 0x19c43f2493f8ca6 0xae41bb8b131dc3 0xd140e28ec31396 0x191c4658613101a) (w 0x26cc089893f10f6 0x352c316493f808a 0x1dd44dd878d151a 0x1c3c52684cd0996)) (q (w 0x359436183ad1342 0x26ce309845f0b4e 0x3a3e747818702f1 0x86c46a8203046d) (w 0x3a3c1b98b13182e 0x33e428489b311be 0x11433887f101d6 0x77c410812d0b9a))))) (q (q (q (q (w 0x3d4309865511de 0x19344798d7f00e2 0xbd43164e8f9192 0x1c044f089310a8a) (w 0x132c080834308de 0x1b0c1d689b3099a 0x3b8e309845f0b4e 0x12e15c83730095)) (q (w 0x15ac46a83971675 0x12c11b818903de 0x141477188df0442 0x22a401a806b1286) (w 0x2b5c62687c101ca 0x184c74786710fe2 0x19340ef88ef11e6 0x232444388710caa))) (q (q (w 0x1734022845f1042 0x2c72025c93f025a 0x1bec0388153018e 0x22240e381110216) (w 0x117c329849b0c8a 0x1f0622f828e8313 0x184c338860b1db1 0x232c088810b0ea6)) (q (w 0x12c0c4887b0c8e 0x5320c4c045073a 0x71c038806b1b62 0x1914444861312be) (w 0x1c1a49fc6530936 0x3b8c2358ea31a4e 0x132c08081030686 0x1b0c1d689b3099a)))) (q (q (q (w 0x184c09685cd08be 0xe74305804a9677 0x34b40358e76989b 0x19c43f28c4d1286) (w 0x21ec32388cb0c26 0xe740258189127e 0x15ac62c404b808a 0x23541018e2311be)) (q (w 0x17720c4cec10f82 0xeb4671493f853e 0x204c46f4c4d8b4e 0x1bc3d68449189a) (w 0x1f040c488d500b2 0x3d423a81231d82 0x1934479865511de 0x6241e388708313))) (q (q (w 0x1143e880d901ea 0x626025839d110e 0x38ca409c58b19c9 0x313630980d908be) (w 0x313462cc60310f9 0x193c44286451112 0xe74671c0450f7a 0x62602581890ca6)) (q (w 0xf1e02280d9078d 0x1f04693c603117d 0x21ec32888c71192 0x6261ce81891192) (w 0x237c0cd84bf0d85 0x2e7c4e5821f07ba 0x19c43f88821068a 0xf1a1eec0450c26))))))) (q (q (q (q (q (q (w 0xf741e3c87101fe 0x11433887f103b2 0x23cc309865511de 0xf7644387d10c9a) (w 0xe741ee865319c5 0xd1465b8ec287bb 0x23246268d268f83 0x10c405249cb8f8a)) (q (w 0x232c4e588c6996f 0x232443d86470ca2 0x114025818907ba 0x15ac120404b873a) (w 0x1eb446f88d5058a 0x6b4018867d182e 0x1fc40a980df126e 0x7146bf8cf900e2))) (q (q (w 0x11423a8445093a 0x1f440c4c0f509ea 0x3604479864b11de 0x12c1ce888701ea) (w 0x5421eec0450cd2 0x336c24e890500b2 0x13d422f8475088a 0x11f40aa80bd114e)) (q (w 0x12fc260890d0336 0x11b4588870b0e02 0xd340e28d6f018e 0xb4c27a845f08ea) (w 0x2bdc6b740bd808a 0x13d43e88887038a 0x12c1ee893788ea 0x23ca4e5c39d008a)))) (q (q (q (w 0x11b44ea877f14be 0x21c266dc45f01b2 0xf744b68ce39216 0x364236870b0d96) (w 0x1144e58cdb08be 0x24342238cb887bb 0x350401f879d1632 0x1ef426380c71d06)) (q (w 0xeb455549cb81ea 0x348c43f89cb1633 0x3d4444804505de 0x272c179885c9397) (w 0x17b24e5c8891b02 0x3b0c2d28435057a 0x1c8c42e8d9709f2 0x162407a80ff1262))) (q (q (w 0x2b4c588870112de 0x131c4e580d908da 0x197444485770c26 0xf7427a804508be) (w 0x17b6025839d1002 0x2b52400c44512a5 0x2214301887d14c6 0x23d24a9c45f0c86)) (q (w 0x11aa4e5c445165e 0x130423b8343147a 0x17b21a1c45f098a 0xe761ce83dd12a6) (w 0x7143e086710fdd 0x191c4788613103a 0x1143e781130ca2 0x131c40045ed8ca2))))) (q (q (q (q (w 0x1f0607a81130fa6 0x184c6cb85d115a5 0x27641ce45d188be 0xe7432385ed0f82) (w 0x23c22f6c04b07ba 0x2b523e0c86f05e6 0x254e30188d70f0a 0x365a51ec60311ad)) (q (w 0x1c8466b89310b4a 0xa3c12a8edb10ce 0x2b4e27a845f05e6 0x24c439185d109f1) (w 0x117c236870112de 0x117c56989528ba3 0xf741ce86510c8e 0x12c2f687c10096))) (q (q (w 0xf741ce86510c8e 0x23d42fa8cd88bdb 0x23c23e0c6c3075a 0x11b44ea877f14be) (w 0x17424a9c45f01b2 0x162c51e45d1898e 0x1dfc4a985d10c4a 0x36422f846d13aa)) (q (w 0x191c32885ed12a7 0xf740258045073a 0x23544e388de8097 0x8dc2b9856f03de) (w 0x8741a78e79047e 0x3a8c07288a91362 0x74c56b88210292 0x38e4540434f9192)))) (q (q (q (w 0x266c1c685071242 0x3940e98da51d12 0x3944e4439d82ae 0x2b5c1a7806b1152) (w 0x2b1a1a7c8c903a6 0x44c33887f11962 0x1d746a843dd8c26 0x249415d878b0f5a)) (q (w 0x7f446f82370b4e 0xcb474083551b7a 0x39445489b1043a 0x2b5c31388210292) (w 0x322446f45ed91de 0x1cc3d682a91a46 0xf7446a85ed00b2 0x1fc40e9834f11de))) (q (q (w 0x232422f81130ce2 0x133a1a7c0450c26 0xf76309845f0b0e 0x114453834f10e2) (w 0x133e5d388f2869f 0x17b644387d1069e 0x2ea23c5cb371291 0x80c76a8241057a)) (q (w 0x1c43c588d50ae6 0x20842718d7f0222 0x294c46a478b81ea 0x12c3c588ef1a16) (w 0x221c1a788f31192 0x1e2e3e885ed10e2 0x310a4a4c353156d 0x2a5c46f8707075a)))))) (q (q (q (q (q (w 0x33f402c839d0ade 0x31c7518e0b1a82 0x38e446a83971a4a 0x208422f8ad7071a) (w 0x387c46481d31b4a 0x138c686894904ae 0xe7641088c903a6 0x66c36f82a91a0d)) (q (w 0x2b7c0ab8b5f0f5a 0xe2c45481010206 0x2b5c68588d50cb6 0x32d43f881d305a6) (w 0x229c27187d108be 0x23bc47988c9008a 0xd3c479804b073a 0x21c465a87f105a6))) (q (q (w 0x117c02288870bda 0x23ba1a7c78b0fa2 0x19bc2b58ded0d7e 0x1ab446f83a70982) (w 0x1c6c6b2847d11fa 0x23cc0678e3511aa 0x21c400b82f313a2 0x117c07a81131afe)) (q (w 0x19621c5c045114e 0x23521cec8f305e6 0x27422f6cec7105e 0x17b44388cb51736) (w 0xe2c27a804508be 0x27440638e668bdb 0x23bc2228cbb0fe2 0x11d41c5839d0bda)))) (q (q (q (w 0xe2e27a87d1008a 0xe7652f89330f3d 0x19a4443838b069d 0x2a443f8434f808a) (w 0x184c41086710717 0x21c475987f08bdb 0x208430982f30ce2 0x7143e6465b8fa2)) (q (w 0xe2a3c5c7d10d7f 0x1e2c43882d3148e 0x3a5a1c5c2c71042 0x19c44cc87f10632) (w 0x77c41086130bda 0x138c15c8bac8bdb 0xdb431e478b935a 0x389459e878a86db))) (q (q (w 0x77c2f688f31c82 0xd3c3e8882105be 0x24da2f6c0450096 0x1e2e1af87d10226) (w 0xd0c236897109f1 0x2f406381010206 0x1114453845f1a5a 0x23cc3c588710312)) (q (w 0x17b4464849d0cb6 0xe2c47787d108ea 0x2f6022804b069e 0xb5c4b284530a2d) (w 0x62670184d709c2 0x6243f88cf714b5 0x7343e6887105a6 0x128406c845f058e))))) (q (q (q (q (w 0x33320c4c12d08ea 0x365c30e84f90b4a 0x338a1a1c613098e 0x1286163838b8f9a) (w 0x13f409a838707ad 0x18c223807b00f2 0x1fc43d6816d02d2 0x12840d181bf0392)) (q (w 0x1c2c35086cb0d3a 0x25bc39187070de2 0x232422f80d908da 0xd3c02580450312) (w 0x240c1e34079817a 0x117c4798b290fe2 0xd3c0258da91042 0x7241c5407b817a))) (q (q (w 0x1c8c55687ad058a 0x11b4385896f0d96 0x1e4477807b1192 0x117c1a780bd01b2) (w 0x34fa03cc04b008a 0x32343e9407b843e 0x126c72c845f0f8e 0x2f603c86031d42)) (q (w 0x5da09ac60310cd 0x3124063817904e6 0xe5c259815b1a4a 0x1ed43df87c71ac2) (w 0x37b20c4c4e31b4a 0x359423e87c9074e 0xccc13181e2869f 0x2e941718623065e)))) (q (q (q (w 0x1b5c365891705f2 0x117c1a787170e1e 0x78e070851d05a6 0x3624001802b18b9) (w 0x38e40fe859d071a 0x34344a48bad1cf2 0xd3c0f18d668057 0x15dc0c4802b01ea)) (q (w 0x1ec46d282d30f6a 0x11416687bb196a 0x12c03c889108be 0x1e444887bd09c6) (w 0x36245d4402b817a 0x33942c485e910d2 0x349437687410bfa 0x117c4338abd10aa))) (q (q (w 0x15dc30187fd01b2 0x1e468c82cd09c6 0xac02280d90096 0x243c3e4402b817a) (w 0x12c3018b510f8e 0x2f403c88910aee 0x18c547870a8313 0x36743ed879b14b6)) (q (w 0x7040e580d908be 0x2f40c481a3059a 0xae02580450056 0x14642f4858919c9) (w 0x6262b88610817b 0x204a0e5c233060d 0x15c46d988dd072e 0x2cdc07a8ebe83c7))))))))) (q (q (q (q (q (q (q (q (w 0x37c06388dd0fde 0x39743f34233982e 0x11406f82df0466 0x180c308857113a2) (w 0x11403c804b0936 0xd3e30187c68467 0x1f3c03c8387982e 0x34a45a542338466)) (q (w 0xac119438b99ca 0x8ce07a8b368057 0x396401543c792da 0x29cc49a82648057) (w 0x357a132c571043e 0x169c68744a189c6 0x996301826489fb 0x2e9c6b6890f11c1))) (q (q (w 0xb7c23a8a8704ca 0x1e40258577008a 0x19645d388d68bdb 0x17b432dc8bf0f8e) (w 0x1e430182ef008a 0x231c1f684fc8bdb 0x23821f6c6591182 0xfb446588f10cea)) (q (w 0xf1c14788dc87db 0xbbc022845f07da 0x11416f847504ca 0x11432d85ed00f2) (w 0xf1e03c860305de 0x13046a683951d5d 0xac1e343ed898a 0x27845f343c79cb2)))) (q (q (q (w 0x1bb437583db103e 0x1c7c02c83d51d56 0x40c6928d591d46 0xb4c28c80f507ba) (w 0x23041cb8b37075a 0x5fc22f87c510ca 0x15dc2f443db808a 0x1d04767886f10d2)) (q (w 0x1b1456d85890dda 0x12c22f8397051e 0xf76022817f00f2 0xf6a27ec5b70f4d) (w 0x2d446e343db87ba 0x21ba1eec51d12f2 0xa3c6d58ecf16a2 0x1474022817f08be))) (q (q (w 0xf6e03c83db07ba 0x1bda1eec71b1ac9 0xf7407a8ad71392 0x23343f381bb19fa) (w 0x117c65a80790c06 0x1144e880e1018e 0x1e41ed8135069e 0x36ac5a884fc87bb)) (q (w 0x4d4298834f0c06 0xf6c693817f07ba 0x114334804500f2 0x199a09ac3c70056) (w 0x3b4c0808ddb03e6 0x146459b8481072a 0x1c1c39c830b072e 0x22121edc45f152e))))) (q (q (q (q (w 0x365c4448b51051e 0x21fc2b88cbf0b4a 0x2a5c380893107b6 0x21740bf804508be) (w 0x1e4015887b078e 0x4d403c8c59026a 0x162c06f8ce88057 0x23743f48135872e)) (q (w 0x1f2440a88911442 0x72c0a843c79182 0x72e62a849b03be 0x1f3c1eec577121d) (w 0x1ed45108e5b0a96 0xe5c28c82df0396 0x1f9227ecb3701ea 0x14c64068e211c86))) (q (q (w 0x152c2dbc3dd118d 0x13f43e2853101be 0xf1a27ec519072e 0x117c23a84fd04ca) (w 0x3ac454843c785be 0x2d6c3f48e9709fb 0x14c640a845f0c26 0x1fa406f8b5d03c5)) (q (w 0x162c29888e11c82 0x315444881df11ba 0x117c46087c9102a 0xb7c72d84708a63) (w 0x250418c8aec8bd3 0x17b654882b91332 0xe5c22f86130bd2 0x152a32cc2d30f6a)))) (q (q (q (w 0x39f472d85e90bea 0x19643e98b510f9e 0x31543da87bb05a6 0x15c41cb82df08be) (w 0x196614c85a28bd3 0x277432dcb131c49 0x2d742a5467586be 0x19d43f2871b81be)) (q (w 0x2d4475a88c70b16 0x20343e28d6d1196 0x14c41cb83c70bd2 0x1645744531872e) (w 0x77c69d8151018e 0x39f472d45e98936 0x364c2c587d319ca 0xe5c28c845f0f9e))) (q (q (w 0xb4c1ee87b5075a 0xb7c22f85e90f76 0x3d41d68397078e 0xe2a1e3c531166e) (w 0x162c2db438b872e 0x3d41e387c50716 0x146422f83ad166e 0xac02580450a62)) (q (w 0x504656438b80f2 0xd0c30888e11732 0x99446e8577058e 0x15c446e414188ea) (w 0x2d4443943c78aee 0x26b447043dd90d2 0x74458983808a63 0x20642c48d308b6f)))))) (q (q (q (q (q (w 0x37c6ea89c50bd3 0x16f441285b70fe6 0xd0c2988cbf16a2 0x1c2c3658397058e) (w 0x1dfc38387390de2 0x24c44b7872313aa 0xa3c1e38a970e02 0x74432d453188be)) (q (w 0x389425f836c8cb7 0x4040e289ad11fa 0x18540f986f90cce 0x375423882e9072a) (w 0x3ad432d87ef01be 0xb4c179830b11e2 0x14c446e886f103a 0x12c02282df0282))) (q (q (w 0x1b2c2e680790056 0x1c04498890d0e16 0x1dfc4b787230e72 0x1c1c3788dd313aa) (w 0xe2c1478397152e 0xfb4240414188be 0x14641ed83ad166e 0x1ce438089e1008a)) (q (w 0xc2e22f8a970e0e 0xc2c1e38141150d 0x12c22f8475051e 0xe2c27a85cd00f2) (w 0xd2c156837e8283 0x85c665428f8cb6 0xc2e5bb8e011602 0xd046fd8ccb19c1)))) (q (q (q (w 0x17a21b6c2b9055a 0x1c2c3658b5b1baa 0x11bc38387390de2 0x28843f4438b872e) (w 0x19621edc265102a 0x2d141bf83ed848a 0x308c17d447183b2 0x39ac16980ff074e)) (q (w 0x1b5c09687db0fd2 0x14c6380890d0e16 0x17a60f581ed0471 0x184c1c583db0a61) (w 0x117c1cb846f05be 0x184424f82c701b2 0xe2e09684750aee 0x23844be8ce71c01))) (q (q (w 0xd7c16f82ef04ca 0xe5c2378701121a 0x196623a80d908be 0xe2c32c890b07b9) (w 0xe5c237870b0d96 0x11c405e80d908be 0xb1c308849f0bd2 0x4b428e84750aee)) (q (w 0x1c1c378870113c2 0x36422f839708de 0x39f462688e0817b 0x162c2fa8b5b0fd2) (w 0x230446e81e3102a 0x50405e80d908be 0x15c4022804b0056 0x2e7c53641e380f2))))) (q (q (q (q (w 0x339467980f50416 0x14641d68b371692 0x1c044f0890d0a3a 0x36422f839708de) (w 0xf6c59488e08717 0xb7c22f82650616 0x4b423a8611093e 0xc6419f837a87b7)) (q (w 0x1ffc6ec82088633 0x2d141bf82450522 0xb7c0ec83191332 0xc6459485308633) (w 0x17d45ad431988be 0x21cc5368e7f0a56 0x1c1c39c851d1aae 0x11406c845f08de))) (q (q (w 0x7b40988814867f 0xf6c19f8319001a 0xe2c0f18611093e 0x11d41cb846f017a) (w 0xac1af804b08be 0x364096851d00f2 0x2a1a05ec0450282 0x1e402584750aee)) (q (w 0x50405e84f5025a 0x355c1858e6c83c7 0x127c308857112a6 0x1e4015804b08ea) (w 0x11b427a812d0a3a 0x117c0a080d9017a 0x254a05ec1e3008a 0x22443e341418c4e)))) (q (q (q (w 0x1f9a0f1c603117e 0x1afc3e343199d66 0xbcc433433f8c06 0xe2e163833f0c06) (w 0x180c16389ad11ad 0x184423a849f017a 0x12c03c802b0aee 0x12c0f1838b09ea)) (q (w 0x78e05e80790056 0x31540e58e231b65 0x180c45f87c71a26 0x26cc07a8b3a8397) (w 0x36cc43387c711a6 0xe2e2e680450aea 0xf6e45f8c550f8d 0x78c1c584718c06))) (q (q (w 0x1e401580bd0396 0x36a446b41cb808a 0x72c2388575117e 0x2f403c802b0096) (w 0x36cc11888d28397 0x204418c42318aea 0x184424f860310ce 0x11d417986710462)) (q (w 0x12c022861309ea 0x78c05e80790056 0xdb419f42318396 0xc6616f847504ca) (w 0x39d425f8a5b1c79 0x1114408845f1396 0x1d7449f89ac867f 0x196c3f38a5b0e0e))))))) (q (q (q (q (q (q (w 0x233465f8eb50b4a 0xc64433833f1b66 0x204446988d7088a 0x1734015804508be) (w 0x2f4118834f03c6 0x180c02580790396 0x2ca43f341cb80f2 0x78e408845f1442)) (q (w 0x22fc0f18d9d10cd 0x2f403c802b0c06 0x35920f1c0450396 0x219c13288cd12fa) (w 0x296c3808d57121a 0x204446b8e7d0fce 0xb7c22f8475117e 0x1140f1860306be))) (q (q (w 0x72c05e80790056 0x504163834283c7 0x25bc39187011262 0x36423689d50efe) (w 0xc2c433414188be 0x15dc2b8857511ae 0x5046ab849f0c22 0x3640f184f508da)) (q (w 0x11d405e81cb025a 0xac025804508be 0x744147402b80f2 0x1e633d83628097) (w 0xf4205ec1b706d5 0xed45454141886a 0xcbc71441cb8422 0x8c6740830883c7)))) (q (q (q (w 0x99608581110df5 0x1f02147c49b0a29 0x3a541bd43098b4e 0xe32185c1cd0702) (w 0x40c0e543198006 0xcfe04f82568397 0xd0e46a856311dd 0x8fa028c0510aa9)) (q (w 0x13e21b6c9df1332 0x24c455f438b8e46 0x158446f43b593c2 0xa5414585ea88e3) (w 0xd4e1a98e448a63 0x54232ccb5319d5 0x13a471f465b8226 0x19ee74084828ceb))) (q (q (w 0x2c9235fc5a917f9 0x1c7e1ac81131cae 0xb923c5c0eb15d5 0x1e9e169833512f6) (w 0x273a3e0c4e50925 0x19346d448138226 0xe261c488769033 0x38a082c5cd0209)) (q (w 0x7ac70440e38b9a 0x2e0058d62903f 0x379a417c1c51d2d 0x15fc35f48778afa) (w 0xa5e0dd82968d7f 0x372a2a5c0df0a95 0x1584361490388ca 0x243e177897c8d87))))) (q (q (q (q (w 0x1962184c5610611 0x6f431b46598aba 0x24ce0df8e3a8c6f 0x343a49acbeb1571) (w 0x6f45e749378abe 0x2e1f5800a927f 0x26a24a9c0e51d39 0x189c4874979837e)) (q (w 0x18de0338636921f 0xaa4bdc1cf02a5 0x18c09e497d8ac6 0x69c09b40638362) (w 0x26c60ad819a9353 0x1f5a30cc6191345 0x6dc39449b381aa 0x2716036814a8e53))) (q (q (w 0x1fa24d9c9b30f6d 0x37c3f349c781be 0x38c41ae49cf909e 0x243434b803886bb) (w 0x96435940399226 0x160463d862c93bb 0x213a2c0c5830afe 0x157c02249df8abe)) (q (w 0x294e2b180449443 0x412536c3351051 0x17ca082c47b007e 0x12402a4a7394ee) (w 0x12612785bd0b42 0x2daa02ac1d31a91 0x7cc16a424f81ea 0x4da16acc6705d6)))) (q (q (q (w 0x7b418342eb91ee 0x2c247bcec30b43 0x29de0ad81851b5e 0x822543c09d033d) (w 0x82611c8dd904e2 0x1daa146c28d04ad 0x70453b4a8b871e 0x16942ac4a7780fe)) (q (w 0x24c423f8987074e 0x1743364a8f921a 0x2ae60d28798956f 0x2afe265846508f5) (w 0x2c2569c2a90f2d 0x1adc6014ad5812e 0x4dc5718cf495af 0x6a406989be95bf))) (q (q (w 0x35ea4dfc2d301fe 0x2b8e18183050416 0x2b7a574cb511029 0xb646dc4adf81fe) (w 0x20f42b0883695d7 0x2c06164823e95db 0x1f2233ac4f10ce9 0x1402592c7e90352)) (q (w 0x9cc0124b29887a 0xadc12b40258166 0x1b0c2fb830884e7 0xd9415381e2856f) (w 0x19c0a4430986d6 0x18ac14385b28d87 0x18ae1ac88288b67 0x3502358c6b10611)))))) (q (q (q (q (q (w 0x2cbe3ed87930226 0x7ac0f68dbf0ecd 0x2cee0088007001a 0x2362573c10115cd) (w 0x309a5a5c57f126e 0x16d25a9c57d0afe 0x24dc5a48689050a 0x110c35845b59696)) (q (w 0x1a262268e3e8887 0xf9a1cdc0610735 0x15121f3c3ad16aa 0x18b2358c9a105ea) (w 0x27843584b4b9c0a 0x27844988b4a8d63 0xb145874b4b8b4e 0x21fc15b8884961f))) (q (q (w 0x27841f34b55898e 0x18439083e7921a 0x90c35c4b5f80ba 0x6dc3c946b98556) (w 0x29b44204b9b835e 0x36dc0f982e294db 0x290c5db82f90206 0x2e7e16986d70d96)) (q (w 0x2e962b183971855 0x141c256c4ad096d 0x2dc0be81750806 0x238c2228b529753) (w 0x2f3e24c849096a7 0xe5c3c189c317d1 0x22d4610886a97cf 0x12fc3184beb91d6)))) (q (q (q (w 0x2ff6180848f065a 0x160c2be8a050c61 0x281651c832d0afe 0x46c50284bf091d) (w 0x281643588e70932 0xc92601c5bb0a9d 0xe5c2a54c23874e 0x28561968a14984f)) (q (w 0x2a0c2bf85830c5a 0x2364105855f1716 0x49c2bf8d23060e 0x181c45a88cf1072) (w 0x426231810891b3 0x1f2c46c866910a5 0x21ac45a8beb140a 0x24c43c085d291b3))) (q (q (w 0xb943d386c10d96 0x16622e9c61305a6 0x15dc65143fd87fa 0x121c5a38a688b33) (w 0x15442aa83070b76 0x12fc2c5891a8f4f 0x1c74301848f0dee 0x1d4c37f844705e6)) (q (w 0x36d40728c550ece 0x184c4c98d2d046a 0x8d674882c7066a 0x126440682f31011) (w 0x51449988210ca6 0x39dc179871c9237 0x36d407286530932 0x3a4411a891b0292))))) (q (q (q (q (w 0xddc15c8d37161e 0xc5211ac32d038a 0x34b45b780f30182 0x1f9417987e30932) (w 0x1fc43ea86531332 0x71469b8377046a 0xbcc43c47d5865a 0x3afc24c891b90f6)) (q (w 0x3a4437d80e5029a 0x1f543ee88870376 0x126c48d47d5866a 0x39437d491b8932) (w 0x246c4c9814d00d6 0x1f7444381bb1d22 0x1244279491b866a 0xfbc1c7837f0ca6))) (q (q (w 0x10c4052824d055a 0x3940b9819b132e 0x34b41968627046a 0x1cc48d81c516de) (w 0x8d619a899300d6 0x66c0cb8b3d196d 0x5407380c10faa 0x2dbc696832d046a)) (q (w 0x1ac039891b038a 0x1fc211ac3351326 0x34b403582351b6a 0x8d648d83351326) (w 0x265c21880430149 0x188a218c1430336 0x1f56172862392ba 0x2e7448dc3171849)))) (q (q (q (w 0x3412499cbab16c2 0x33524c9c69b13aa 0x1c141e04a0589c6 0x2c3e4e087829507) (w 0x2fa259ec90717d1 0x30964838beb872e 0xb40484c438dda 0x34d2048c17b02f2)) (q (w 0x74239417989b2 0x1cb434e80d7027a 0x37f200ec72312de 0xedc2a7417b8ac2) (w 0x162c48f44d98b86 0x6409b4c4d8b26 0x2ee43378c5d8276 0x1b7437089130d2e))) (q (q (w 0x2fe45eb86b298cf 0x30ce0f18c3298f7 0x4dc09e803717c9 0xe3c2454be598d2) (w 0x16e431686fc98d3 0x184c3b64c898b4a 0x25341b1476d866a 0x1bf426d86451746)) (q (w 0xada4a6c58b0eda 0x2b41834c8d898e 0x126c5b940ad979e 0x324c02a8b4e979f) (w 0xc141838291044e 0x21da02ac49b1122 0x2f5c3108c938c2a 0x324e30b8c929947)))))))) (q (q (q (q (q (q (w 0xdea166c6450599 0xe6a656c1d91626 0x1d1e6a687470de6 0x3592658c4951d41) (w 0x1a4c4de890d127a 0x1a4e06989a90d2a 0x2f2a49ec57713b5 0x17a24d4c4eb09ca)) (q (w 0xb1c2f449db8aee 0x3b5403982d0996f 0x7ac00682470472 0x2f2168c24d03da) (w 0x25343b1880d0dce 0x1c00882a91aa2 0x54205ec563001a 0x1b9c1b581a313e6))) (q (q (w 0x1cc14f85db0ec6 0x162c05e87671676 0x1cac24c84750ac6 0x4400680070ede) (w 0x1d8e3018810817b 0x3400386e9017a 0x166437440bd8022 0x1c05e86ff1973)) (q (w 0x2f624c8011001a 0x3400380111971 0x177c61287589973 0x444a6880d088a) (w 0x162c2b0800d000e 0xa7c1548b3a929b 0xb442ba8810984b 0x1fdc6128535129a)))) (q (q (q (w 0x1dbc3958cb9103a 0x1c00886fb0932 0x15c42a8476f801a 0x16943fb876f102a) (w 0x1c37d81ed017a 0x36da05ec011001a 0x9f401e80bb0042 0xd8c5b58a3705ca)) (q (w 0x1e3c37386d70d96 0xcd41698da11912 0x201400680070022 0x15444f688150c26) (w 0x9340f688150aaa 0x386c4ed476f904a 0x1dbc1f886ff0fee 0x18143af811513ea))) (q (q (w 0x1c00886fb100a 0x1dbe05e8825001a 0x1c0088b630e55 0x15dc3744811801a) (w 0x1c00883f10dfe 0x1ba24a6c805001a 0x253440a89f58ae2 0x253600680070022)) (q (w 0x1dbc4a686050ff5 0x3400380110df6 0x2f640880bd104a 0x4439588130b41) (w 0x1ba22d0c00d000e 0x205c2af876f8056 0x20240088007001a 0x16ec5344811817a))))) (q (q (q (q (w 0x20542b685550aa2 0x208405e81ed1022 0x20464108763001a 0x201437d83f10b41) (w 0x3441086050ebe 0x204440e8011000e 0x1d642fb8c7c8b43 0x162c22285df08fa)) (q (w 0x20343228d2e929b 0x24dc17a85a5129a 0xeb448689e11692 0x185435f4937865a) (w 0x187c74583950bb6 0x1dd436087330eae 0x2014197858b126e 0x24de28c82d3103a))) (q (q (w 0x3a2c30f88d107e5 0x245c21f843918be 0x1b7c03c8913137a 0x20141b1858b0dba) (w 0x1bdc49b82d3102e 0x3094168855b0aea 0x202437d82ef0fee 0x2074302875f017a)) (q (w 0x168437e85351022 0x1c00680110f6a 0x2e9c39540799042 0x342d086fd00f2) (w 0x1e63da8011000e 0x1ba40f6800d0261 0x208405e8079102a 0x3400380110f6a)))) (q (q (q (w 0x1c00886e880f3 0xeac1e840bd801a 0x38400042d1882a 0x268a000c2d3019e) (w 0x33c4b543f38836 0x346e286e8882b 0x1e40e2814d01e6 0xb7c00380110f6a)) (q (w 0x66c27680a48837 0x1686126800d132e 0x19444128235059d 0x5cc1bb837b0c8e) (w 0x3cc0b3841b0b42 0xcb44108499029a 0x71416f824d048e 0x34008871d00f2))) (q (q (w 0x3ce3da800713e6 0x2cea11ac4991151 0x44e84247858a 0x20140798a430422) (w 0x162c62183d881e7 0x156c37b8449072e 0x276c2f48c35103a 0x7ac00680070022)) (q (w 0x2e841eb424d83da 0x208424c815100b2 0xb1c40e85610892 0x2082167c7b500f2) (w 0xb3c11b8059049a 0x1d9a126c1ed03d6 0x1c008824d048e 0x1ba403c87b5001a)))))) (q (q (q (q (q (w 0x71407986d30de2 0x34008871d00f2 0x3ce3da800713e6 0x158422289830ec5) (w 0x32dc4068059103a 0x94c0f68c5506da 0xaa123c0790f6a 0x2f440b82470ab6)) (q (w 0xf0205ec82101e6 0x31c0a940f38842 0x37e463a89a0848f 0xc02126c9310b4e) (w 0x2f439583451026 0x7b400680070022 0x2f675d80790f6a 0xcc2115c22b1b91))) (q (q (w 0x2e941c542539836 0xcc63018820859f 0x186a167c445059d 0x8dc3fb436d8672) (w 0x177c1ec829f00b2 0x2e942c586ed0eb2 0x158c22281ed03d6 0x1c00886f7072e)) (q (w 0xcec43b438b801a 0xe4c2c889008837 0xcc6198838a8843 0x1cba1c5cafb19e5) (w 0x11409880d917ce 0x205c0f6847508be 0x4c6008800d000e 0x1cec0f6c9d508e5)))) (q (q (q (w 0x1d7c39780d917d6 0x125430886050ae2 0x162c2b181310e3a 0xcc44068653072e) (w 0x4c6008800d000e 0x2f462a85711029 0x20343fb81310f6a 0x1c00886f70662)) (q (w 0x1d7a098c603001a 0x1c00886050cd2 0x4c60988079001a 0x176a198c4030a21) (w 0x15742d38613187e 0x1cdc5f545a18b16 0x3b461645df8ef6 0x17a60f587b500f2))) (q (q (w 0x1c00681311151 0x125424541318022 0x82c2ac872e8ec7 0x20163b188a88ecf) (w 0x2046098838f09ba 0x4c41c782350921 0x373c0da8d6113e6 0xf8c1f483ef1022)) (q (w 0x3582408c4750262 0x136c4024235846a 0x1212402c131071e 0x181416b481385a6) (w 0x4c41f183ef07d2 0x20963348730902f 0x12fc27d48d18932 0x1b944bb88d10916))))) (w 0xe3c40b875f06ca 0xb5c4028dcf1022 0x4c41f183ef07d2 0x102f)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6287759922768338584464570089381894),(4,119860593524869),(5,8191286701821307068551),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(14,194065949990917),(18,515044718533180521813973803150),(19,103366240837765),(21,92915846938711),(28,1042470337879146586326182313991),(34,761166618121920564),(36,596757225156450586629024088233),(37,77380661164101506740494489),(39,126457663250575),(40,1044962120431755399),(42,616566985831266842747486806166),(49,1261043631469527057),(60,12886237208),(61,9187518997881305768087),(72,544755279439118145865691381904),(73,1585320401457127453),(81,8301967182757513920662),(86,75264155635147255405789281),(94,10939588632),(95,1085495069048692902),(97,486445941139456082),(113,15717068780757343856017412),(121,126457864577158),(124,8523538452),(126,1261055726097432583),(130,6936816843473419098913175859511300),(131,767606847874518221259964350482),(132,25994967578498026805706756),(148,118209782292615),(151,2793599),(152,1335409),(154,4169432590550445760541),(160,1477295583722520644),(188,77379554463065167384281233),(189,12101573075742046683204),(191,1491011),(196,1153058409308422313),(199,7121294493398921978018),(201,436900845263912992),(202,7584145509),(229,3800421137435417001991),(241,14905446628856175190060),(242,7969754636150751002757),(243,633902075796053850299794063534),(244,93701196901641104059154454),(246,28790259732),(250,1315079681447600132),(251,1315106069726666756),(258,99517413433477),(260,71637415128336662732808358),(265,32038674285319895036256262),(266,3813849393540736296073494223545724861287546884),(273,1044962120432017543),(274,8560329690579020873862),(275,1035923583082487942),(276,1035927981531652230),(277,279807698175894996663237214240),(279,1044928031409627173),(280,824253300950188182),(281,83020040937559),(282,4422102624560477789119090802065432),(289,1751958533056086060),(291,972865490711019541),(293,1585336894333050960),(294,8377088302537625830236600247443526),(295,11437661439067005837365),(296,4501514521223411597409),(297,2576128492272046993798201755557932),(298,1585336895406874711),(299,102266259734690),(306,864775251229179968),(308,140204444229727),(311,869298644079460514),(313,8892168410377017901201),(315,8744747577974843482260),(320,4169419077552540491805),(321,13208337187768711503919),(326,860289795288826018),(327,77380439947316950446899353),(329,999899734335553686),(331,549711874340239876355876110484),(333,131957436235919),(334,1153027619626958993),(347,572019281996005463),(351,869296994543485073),(358,140204444491959),(359,62129185759326),(360,108210962388052657274740804),(362,762603104460553606615871422470),(363,136354073264332),(366,262462330902642123870004674578),(373,1589788262325731348),(377,69825498636343),(383,105565801316508),(388,122113314206249757130022944),(389,9445746381770938720418),(390,15237560078127449128986),(396,13691822215),(397,851279847053607069),(402,122060220711095),(403,1153058409375604889),(405,725141669192409158),(408,77379554490087315038904480),(414,869299743725289634),(415,837764099563708551),(416,1148524020670759074),(417,136355549839465),(423,136899399024664),(424,1400667318371532822),(425,140200551743650),(430,628940642424331268322118254734),(432,911158025053409133867278262305),(438,1720444884026351671),(446,7969862720892540469396),(449,80273342496835),(450,3911115110478472429574),(451,1121479877682978840),(452,3911083585281550499844),(453,11400479695804758941721),(454,13691822212),(455,896305396087570564),(458,1603338648727339085),(461,12101532542244747419653),(462,572010484829003831),(465,15302492357),(466,1144046262788145326),(473,12618036870511105556559),(474,124826276857169123925016614),(478,126458200178887),(479,1121523314164293758),(480,126457663250566),(483,1121524411662205030),(485,102769025213233672015216645),(487,10330541510782464761876),(493,75264192587187691981635608),(494,9187564016281567674422),(495,15053020595190753755202),(497,923326993851793540),(499,68623504908040331697782761134466580484),(500,932334193106534532),(502,77380144830940265879830703),(503,986377388634980484),(504,38387564200832184520990773),(505,2150170653798176453410861072367660),(510,13429734148748914237484),(511,1878056575118319633),(514,9445818464106941358256),(519,16108069005),(522,1787965339506745350),(524,886471457437845056170932953120),(525,2576145827059189989532399892381751),(528,208930027216973),(530,13245334269153927553118),(536,4401753353801517744990785513848969),(545,479170744036687511012086748975743252226080),(563,1540278906014343187),(568,136354877808745),(576,56631627595863),(577,12752183449),(578,2398355982999064150038),(592,9445881507354093748381),(595,186923352809492),(596,8782530966338704749247420566749190),(598,123160135041179),(599,72845344589573134576918664),(604,1153058409979510953),(606,15034196124),(615,136351724019838),(616,311992929939422362203222278210),(620,1148545463832207567),(638,9445602264382564483229),(653,1040449722765156487),(664,9445818463007429484711),(672,13691822217),(677,34155991781798048770203677),(683,9408924972108949561510),(700,193520556580881),(704,572015982051573810),(706,4685896380920317272089),(707,8188108882),(716,1148554810352140457),(720,572019281996062768),(721,77380144857964065150337196),(727,14093884496543895789647),(729,7748786679091591283086777245089855),(730,487322567291523635773375323645597236953154),(731,77378373691277921869865113),(736,99516339634323),(740,229251731570733),(741,1144045712428294318),(742,548888),(744,572019281593294868),(745,38387564029693198986551316),(751,1715930838636224613),(755,999917878962077849),(756,99516742344728),(758,1153027618821652637),(768,1927607717301207090),(772,67077457879122),(780,2576170584952838601561957374214188),(781,1720444884026376251),(785,20737638508),(789,140200551710774),(795,77682892686552560770883719),(812,34156213174254881670037540),(813,972878135564640392),(816,1751936540138848260),(817,8191210140627708854419),(818,1769950938648330244),(819,1787965337157812228),(820,434201),(821,14352044320389790793794),(822,1823994134176776196),(823,1842008532686258180),(824,67076048199709),(825,27984830484),(826,140202699489448),(827,549492487161913373),(828,2793580),(829,100616857993369),(830,56630687481876),(831,1193490186344906756),(835,3481873),(836,8892344073304957092008),(837,7969808679346279424133),(838,3186967),(839,19647332212727234408218646),(840,1603338648727216164),(841,31133049881308641494245398),(843,3449113),(845,3514649),(846,3547417),(847,2629917),(848,3547421),(851,3252517),(853,3252519),(854,1540278906819895303),(855,3350823),(856,1022571721747150195295640870967),(857,1783483730447679532),(858,1819512527466643500),(859,1842030525603495980),(860,33853833920188962826453008),(861,2271773491464582780496249394085892),(863,279808000370424893023302664236),(865,5903647236803349586055),(866,7248584786),(867,13208440776058035019846),(869,3547445),(870,8117414157133615939717),(872,3449143),(875,3547447),(876,1878068121400131634),(877,80273342496875),(883,3547457),(884,92368775725188),(887,4169419061608480645128),(888,3481929),(889,3514697),(890,1945622115810689074),(891,1026900988382969956),(892,14610298737421724516418),(893,864771401797632064),(894,1143994578694602878),(895,1080944183911415920),(897,8191327255110284394548),(898,122060287959175),(900,572024230133874750),(902,1873559574171746374),(904,7584129106),(906,572010484828708881),(908,311992929976338370547801489474),(909,34156139369263086596169757),(910,963850593599782998),(911,77077876473537962840424601),(916,508960088569397265),(917,819735405523927094),(919,1035908187637710950),(920,684627416702812184),(922,1878060425221546052),(923,3449189),(924,3481957),(926,2924853),(927,31435871794170938528153608),(929,3449191),(930,3481959),(931,48851238470740615188549726104797241349),(934,2271899778577775274351287710793772),(936,7674638256168252850309),(937,1008886589873487968),(941,77378373745326065200660625),(942,3481969),(943,810728206269186100),(945,1121520017173307590),(946,1860053722890649650),(947,71938391835322846611816487),(948,1116993323170717828),(949,1044962120432017577),(950,4685981957009818705968),(951,5387052824448138543191),(952,1657386792057839633),(953,1035926876180766772),(955,1441187618107924505),(956,8855473082259450224692),(961,186923755388948),(962,139653278580805),(965,66497856775238581711151237),(970,508963939276038161),(975,14093884482798926438455),(976,824251101054427268),(979,8892375605649710964902),(980,981897982155816976),(985,1035946675980648595),(991,9408924972660719100111),(992,1148538315932745878),(998,1153027619761291424),(1002,549498531724279828),(1008,508962287592349713),(1014,10330424396850718212115),(1018,549492485215731741),(1020,9408924951217087725728),(1023,77379812613877415105822880),(1024,508960090515759126),(1025,886458763938104537795170590758),(1026,77077323003619972412899441),(1027,436893148883689497),(1029,62126769414176),(1031,4685909895567288541209),(1032,64985149857110766748442657),(1033,2398355982999265476630),(1035,631414405185401050965301796926),(1036,17114603713),(1037,38387564205356125449076774),(1039,1153045212618424485),(1041,75264081690505387768029236),(1042,684627416702812213),(1047,9445602263832808669337),(1053,881501563393400308432514744324),(1060,9445881489758954578080),(1066,229254952820761),(1071,18112881628078557490001839648753885188),(1072,2398315447853504561184),(1078,1013431426018943123),(1082,1153061707238965410),(1083,34156176199688194714189870),(1089,2150098843603384418180325745795078),(1094,186921540362265),(1096,1121528813467279513),(1097,11363649242107861958661),(1098,306262368525139988),(1099,1013428675696337044),(1100,306262368525123592),(1101,1062977070777794597),(1102,7969961814377993674887),(1103,436886549196644360),(1104,3837359660480470450184),(1106,107606942578448361772064836),(1108,136349240836228),(1110,118210788769887),(1115,1720444884026400827),(1122,15089936610131060293671),(1132,7181353014),(1133,1720444884228038750),(1138,7600954875310838562950),(1140,13577312602189103489072),(1142,1441214007528112173),(1146,1540287703718486098),(1147,12282331286),(1148,846776247090651269),(1149,210015244501054),(1150,188022797295638),(1151,6383316631413488566420),(1153,436899197472735252),(1154,468419446592536584),(1155,3416421),(1156,279807698323500494243930701892),(1157,169328482099225),(1158,3383639),(1159,9408663684156731105303),(1160,1481735960290443286),(1161,3383607),(1162,2287643992258695602198),(1163,3416445),(1164,3121505),(1165,8892199942172083364002),(1166,572016532814282784),(1167,762601289780493551067883257862),(1168,131401304367238),(1169,10330568524683647590420),(1170,14093884496544566927422),(1171,13577312605488242360365),(1172,1477237858758156356),(1173,1396149973036736534),(1174,22817726484),(1175,136904097587353),(1176,3383679),(1177,77380144799395826363547808),(1178,7748194942241286616875219410231340),(1180,3121521),(1181,4501514521223411597392),(1182,9187564022331767816328),(1183,779215654804922503),(1184,106115691282594),(1185,972883632652992648),(1186,13208364209916567396422),(1187,2892061),(1188,9408839379524223475862),(1189,1535794549719973938),(1191,7674552683927042113669),(1192,9408708756992618053774),(1193,8191345248616529993875),(1194,3137889),(1195,38387453493361538668937248),(1196,7121289985950399873177),(1197,1441205211435089949),(1198,3121461),(1199,7969682573058013659200),(1200,140203907596481),(1201,140754602877121),(1202,1117016417478754461),(1203,106115690905654),(1204,140200014823574),(1206,17114259606),(1207,3416405),(1208,2892117),(1209,972861642084778017),(1210,3579091736498885148704),(1211,3514721),(1212,7121258456904046452884),(1213,7969700589106596290696),(1214,761170466546950231),(1215,210015244632158),(1216,3449173),(1217,468429892422860808),(1218,136904298913942),(1219,115465033918161135642271766),(1220,210015244632126),(1221,14093884496543291547703),(1222,572004986733994039),(1223,77077913344508114605703313),(1224,38387453479834795660148768),(1225,1932092070575652884),(1226,7748766872050630666602952947974206),(1228,869296994543542434),(1229,8191061518541202309262),(1230,1387138925356941337),(1231,14130714927699797540944),(1232,124825649627337670324174870),(1233,262470492037476332793191841836),(1234,100616656568455),(1235,125356405727284),(1236,9408843898519966613556),(1237,12282150975),(1238,1153061705292841113),(1239,972865490711134229),(1240,8191340761509778399382),(1241,92369446961173),(1242,59848580340445931772117127),(1243,140202229817497),(1244,14093884491596093440062),(1245,229256362385485),(1246,3416373),(1247,3579060193707361017881),(1248,2793781),(1249,2924885),(1250,65287897906426778783719557),(1251,1035913683047718933),(1252,86321730322579),(1253,4169428084752600719442),(1254,1121523315171057833),(1255,1026919681556774933),(1256,434196),(1257,436893148883714068),(1258,3514709),(1259,169880049975316),(1260,12953510038),(1262,1783520567308533806),(1263,1026919678134247476),(1264,3383655),(1265,2941285),(1266,572010485097414688),(1267,9445881507353825247385),(1268,77378373754332164943773841),(1269,8560329678483520290951),(1270,1144046262788087982),(1271,9445818439365110866080),(1272,186922815430681),(1274,9187528014423926030468),(1275,9371635123209427206198),(1276,2398355982999265525792),(1277,549468294953017369),(1278,14056905430107817787460),(1279,2531450),(1280,140204444410009),(1281,1040449173949046870),(1282,9445881507352281366685),(1283,571992890495352870),(1284,15237582613718174720038),(1285,77380661164111952100982929),(1286,4685765758937930711072),(1287,69823350947872),(1288,7969714102104837128325),(1289,1035949974583173326),(1290,14429904959),(1291,2271904730338006202848682145497134),(1292,3449175),(1293,3137879),(1294,17614360255192095367082413535133007911),(1295,3449161),(1296,6235476935105957257268),(1297,4169432588350617026568),(1298,32644834516288610958344200),(1299,3137847),(1300,38387896201690914952200230),(1301,14647012062339038109700),(1302,123314603042287727034376258),(1303,3416186),(1304,2891898),(1305,67076719509536),(1306,194068164886560),(1307,169328482099236),(1308,118210252169369),(1309,2793801),(1310,139654687866980),(1311,98966515687445),(1312,508962289740283936),(1313,1396149973036736550),(1314,4686022487209387999264),(1315,3557179421),(1316,725161460133134404),(1317,210562987049040),(1318,3514711),(1319,12101573076290661130248),(1320,3375226),(1321,6235508461952616292404),(1322,69825498636358),(1323,11437553318590417379366),(1324,22818234450),(1325,186922480082973),(1326,436900845264027680),(1327,3113087),(1328,572010484829143110),(1329,125357211033664),(1330,1585329197751713824),(1331,59380138115104),(1333,63475687685751986537701670216299954228),(1334,1144014372185055295),(1335,188022797295686),(1336,187470289600532),(1337,871587167801756670391388741664),(1338,2398355981899552522260),(1339,68007870329103000978653317),(1340,193521630584864),(1341,436900846740176918),(1342,9445818464106941382829),(1343,72544367756494956485935258),(1344,77380144857964065150599372),(1345,8486502191785355886791),(1346,1121523316177813670),(1347,8191286718314249896081),(1348,21542944876),(1349,574474000446768720772995268740),(1350,208915397484589),(1351,124830114018639879542071318),(1352,1153027619291414685),(1353,633897844481704544924962390160),(1354,22817841172),(1355,22817841234),(1356,136901278072884),(1357,3121493),(1358,25569034260),(1359,25504153620),(1360,2531348),(1361,45083533918237),(1362,1153027620231151773),(1363,13208422760010325221414),(1364,1860040527677186103),(1365,572010484829044756),(1366,1585329197751148561),(1367,2793594),(1368,2398355981899552555040),(1369,67076987723801),(1370,16711483492),(1371,14942159951025246642180),(1372,6641476413471297085465),(1373,56825896815999337094086789),(1374,125356539945014),(1375,1540300897656692758),(1376,1535784652907249672),(1377,22818234436),(1378,810727104274112564),(1379,208915397484645),(1380,3025396646222932115473),(1381,12080971801),(1382,508960088770478100),(1383,23958863980),(1384,417812),(1385,756683909819277361),(1386,7674566190327542120583),(1387,277332120402588641210264829996),(1388,193520556818509),(1389,3416132),(1390,34156213156237183216386080),(1391,3209981195944173182996),(1392,3837359660480604962848),(1393,7010586963373066010711),(1394,508962289740202016),(1395,14647106643980540108804),(1396,1148554810351706214),(1397,2150098842696874529921138170052612),(1398,131956831748201),(1399,92368640614409),(1400,154487893917728),(1401,186930197839892),(1402,864776896871931929),(1403,1220661),(1404,869298094457880736),(1406,113260906021007),(1407,1013430327178879174),(1408,8892375571561427640456),(1409,228706002673696),(1410,972895730301067411),(1411,369312763308326932),(1412,140203706245310),(1413,22818627666),(1414,136903559774294),(1415,169881325158420),(1416,51682885156884),(1417,869298643609600157),(1418,2398292919958219440136),(1419,963854442091814998),(1420,572013784035155988),(1421,140754602959038),(1422,8523497492),(1423,1540278906014556182),(1424,69823350890528),(1425,27985395820),(1426,8486204919017993150497),(1427,38387564200843730533793814),(1428,193520556679200),(1429,15385134050509878386741),(1430,125355600781421),(1431,51082871952001190483689488),(1432,29319919505397767626555414),(1433,864795044384964763),(1434,1144031964371361887),(1435,56631627538454),(1436,5838905373),(1438,15385071003415039746116),(1439,436893148682518560),(1440,8296352310013454361379438493581316),(1441,136905304703076),(1442,77379554359460933263442077),(1443,13356163207),(1444,1612345298226176038),(1445,124826276857169123924959294),(1446,314470321470415540720478142508),(1447,972869339471618183),(1448,140204444623079),(1449,1657456611449176161),(1450,72544035543912610829885504),(1451,77378373722804218773110941),(1452,186923755429908),(1453,549498533670461469),(1454,59380272234516),(1455,7159948112750666827515162131636233),(1456,9445818439364976591008),(1458,77380144799408473029337248),(1459,77379554476576516559077533),(1460,23019012164),(1461,11437553318590417379350),(1462,12282282007),(1463,972865490711134341),(1464,1153058409979633880),(1465,1121528813870391512),(1466,1153027618351849617),(1467,140200686051494),(1468,1080981565830127687),(1469,4501514520123631337520),(1470,1873567272162672702),(1471,12101573076290526912520),(1472,127005875159175),(1473,15348186522466875359270),(1474,7674638256168252801159),(1475,12282355862),(1476,38387564200834382403084296),(1477,13208364209916567396390),(1478,1148541614534877334),(1479,100615380787239),(1480,118207835963539),(1481,1148518521837469846),(1482,72846082459336082153635976),(1483,9408915964910768808070),(1484,140200686051478),(1485,702640713217089569),(1486,9445746381770133438626),(1487,8782535928677774487155115309834286),(1489,140754602934335),(1490,27985322085),(1491,17114259609),(1492,4401748402645823513273701432918152),(1493,9445818439364506919072),(1494,9445881505701738938530),(1495,118208037290131),(1496,118209647976595),(1497,1116998822943662096),(1498,572010485298741280),(1499,1396163717401862163),(1500,1396149973036507155),(1501,14429986999),(1502,136353871831094),(1503,1585336894333083680),(1504,140754602877111),(1505,136354408882380),(1506,257522057164172478927826354196),(1507,981897982156210240),(1508,62870636594536924620849285),(1509,981897982156111924),(1510,53199119357155448965939336),(1511,1121528813870391449),(1512,972861642218995745),(1513,3113067),(1514,208915733028965),(1515,3113019),(1516,136353871487108),(1517,14094753694022032171055),(1518,8301741982433502462088),(1519,120411020517526),(1520,9408960972862650105908),(1521,13208337187768711176199),(1522,841883855432596261045524439060),(1524,13134568226422474448964),(1525,1603340847951962213),(1526,519972560299795235629690440237428496515116),(1527,1441221704109482016),(1528,14021128836867211173956),(1529,12101532540046328512520),(1530,12101532540045589946385),(1531,1026940575633997924),(1532,1711543784623677472),(1533,77078171625947843949756606),(1534,945851479941213921694813511790),(1535,972895727079120967),(1536,8892262985418631422092),(1537,1085495069048955078),(1538,981902380337037398),(1539,1116971878934913049),(1540,9408924967160811716770),(1541,9408924972108614082722),(1542,7261652348774667755357265938145318),(1543,193520556695584),(1544,69825498693664),(1545,1153061708514517214),(1546,1148554810352263390),(1547,7584129111),(1548,549498532529684512),(1549,122408425186410819356295234),(1550,119688342092277903713206338),(1551,77379554490089514531528857),(1552,17114521783),(1553,122060220588103),(1555,4169432590551519502365),(1556,122060220317767),(1557,1878063174000615492),(1559,15385071003414905503812),(1560,72845455265533976401526924),(1561,1000287590675131504844381454358),(1563,436900846404632596),(1564,1860056473280561214),(1565,14093884496544365289527),(1566,1153058409375604951),(1568,4686022494356415168544),(1570,463918594066161684),(1571,1153061708514181295),(1572,9445881516150320627874),(1573,6493974569610130817159),(1574,762605220375885837396548403206),(1575,74961665921328464109158536),(1576,106397573658627413702639648),(1577,140203706212542),(1578,1121523865665151129),(1579,60819442221792752143612678639035203622),(1580,136902083379264),(1581,27985223757),(1582,1261025489527685125),(1583,11437445232199360462895),(1584,11437445226701466550279),(1585,136349105725449),(1586,1148538315999994054),(1587,8296300305348318085153005750108166),(1588,67103352950414751847989380),(1589,1148554810150944999),(1590,131407076188294),(1591,193521630584926),(1592,4501491996077509025817),(1593,1585320401456857105),(1595,4685981960860727042128),(1596,68010157747887788702957702),(1597,119697677108554466792423456),(1599,92369245626500),(1600,9150557926050648621188),(1601,62129185759264),(1602,3210012722242485690388),(1603,1544804499364626494),(1605,15101255833),(1606,572019281996030039),(1607,92369446150165),(1608,3579091736498884837398),(1609,4538408008819061309486),(1610,508963939276308548),(1611,999917878961954969),(1612,3137658),(1613,3137663),(1614,436900844458475549),(1615,7969961813278951940243),(1616,1153061708313141463),(1617,14020034462705770840110),(1618,1035946675980648582),(1619,5050894465311373113922152805220505),(1620,118757524643975),(1621,1612350795918622799),(1622,77379554359468629844836509),(1623,972865490711117959),(1624,1121528813467656361),(1625,1148550409084076185),(1626,45083668160541),(1627,1085495066498506915),(1630,756691059329900678),(1631,1121527164670107745),(1632,69825901371479),(1633,1144006671241846871),(1634,5903665252851260727429),(1635,100616589467780),(1636,815243902068105350),(1639,186923754954777),(1640,1540287703718486038),(1641,9445881502955711504567),(1643,1121527164602982497),(1646,463926292459585556),(1647,1279107508472094740),(1648,1148554809076883646),(1652,3984965149813350367252),(1654,436899197472735254),(1655,62129655521312),(1656,62128917159968),(1657,12617964804669589348377),(1658,169328482099220),(1659,187470289715220),(1660,7969754636151019479173),(1661,140204444467393),(1662,761196308224704647),(1663,104466222637203),(1664,1153061708514443439),(1665,10330613566177009647636),(1668,13208364209916567371863),(1669,136355548799063),(1672,4685981938318121033781),(1674,14315015698960621871108),(1675,1031427680908943508),(1677,972895727079465095),(1678,968373436022988947),(1679,9445881514501254799550),(1680,8191327264457945718919),(1681,127005875314838),(1683,136904230862944),(1685,9445881516148374446233),(1686,972883632652992660),(1687,1153061708313141438),(1689,9408654724793481052317),(1692,118761685901462),(1694,4501446951832146821140),(1696,761192459732680849),(1697,77077913146324988097437841),(1698,1144046262788145329),(1699,77077876473537963310186646),(1700,98966516703367),(1701,2576128490155799620174094440783916),(1702,886453928013460644046087569431),(1703,572017632325910560),(1704,13577312605488242237457),(1705,999917878962151559),(1706,1121514517668503687),(1708,1842008535035191302),(1709,1044962121572753543),(1710,9187523510829600923783),(1712,981897982155882520),(1714,1540287703248683030),(1716,1153061706366836926),(1717,67103352950413652806238343),(1718,8523653207),(1719,74961665921310322167300244),(1720,8560068465856640852101),(1721,1040457421293019305),(1722,105565801316527),(1723,1396163716931960851),(1724,1013428673683030152),(1726,127006345191593),(1727,136349710737540),(1728,69825498636310),(1729,14093884491596093464663),(1730,12282175551),(1731,1603338648727339044),(1733,131951059804241),(1734,140203236507823),(1735,1008890439305035872),(1736,14094316844858177626215),(1738,9445746381771072995481),(1739,1720444884026662999),(1740,16644243509),(1741,1873554624288948232),(1742,47832447229977),(1743,4685981958661636661328),(1744,571992890495377446),(1745,215421516141055859897210675204),(1746,77380144799411770892746909),(1747,13577312602188096593959),(1750,7748766888976957276835357435682910),(1753,1121524411662123108),(1754,1116979029519540358),(1757,1747451633954234372),(1760,262470492037476332792856092678),(1761,7969754636150751019153),(1763,1080989269927657559),(1766,140204377038901),(1767,1008926177124515936),(1768,1116979029653635204),(1769,12101532540046865457220),(1771,999917878961954963),(1772,1044931881915957381),(1773,119687567288493311217205314),(1774,1008906931979452512),(1775,227056332455986),(1776,1143998428126150782),(1777,262470492037444807595464499206),(1778,123315119627687931564097602),(1780,7305658333200229924999),(1781,1040449723704877209),(1783,1148550411634647206),(1784,118209782268057),(1785,27985223762),(1786,972865490711109768),(1787,1035923583082487951),(1788,1720444884228038718),(1791,12752183459),(1792,1153061707239137463),(1795,7969961814378463568008),(1798,1315079681447600149),(1799,968361891083747464),(1800,106113677393944),(1801,9187491977934352736390),(1802,3416191),(1803,69823350890544),(1804,12282282137),(1806,11806353092076257017881),(1808,869283249036984348),(1811,12953510041),(1813,981897982156128310),(1814,9408708777335999340706),(1815,77380661164108104280064160),(1819,69519950026403262925840521),(1823,119860593524904),(1827,819754098428919829),(1828,59243416400319521383055493),(1829,208927879241764),(1830,22817685581),(1831,53175367061162517162098536425369780230),(1832,1008905282778824725),(1833,1117016417277452433),(1834,13134550211474074664996),(1837,98966516727829),(1839,77380661294707545201705110),(1840,88520954478620),(1841,88520953921552),(1842,7969754636150751002769),(1844,92369782513692),(1847,17114259479),(1848,1013408883010633749),(1849,6494042131851214160008),(1851,8264848494286016135264),(1853,783720904035377307),(1854,9408852893622244491421),(1856,105015642783906),(1858,1153061707239252167),(1859,6715263423305535332406),(1861,1387164214124494893),(1862,1013398437112283152),(1864,761194658957279365),(1865,1013428674756812935),(1868,77379554359466430687420578),(1869,1842008533156143110),(1871,1121528813937500376),(1873,5645379301272461942805),(1874,77380144799411771899764896),(1875,549700692219197857197966205078),(1876,8892344059558377046173),(1878,70126110063690805182537894),(1882,1148554809680715945),(1883,8412404431376664789092),(1884,1715941284600668222),(1885,1335348),(1886,15033172020),(1887,9187491944945446731924),(1888,136351724003460),(1889,100616857993366),(1890,6678505071188846551193),(1892,136349912072213),(1893,1035927981732978822),(1894,594281345004011761899538546821),(1896,23958691922),(1899,15200626083974682779665),(1902,9482747976646218530880),(1903,8191210140627708829838),(1904,8264843973640401379381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x340c09d80cb156d 0x1cb4405869d03c6 0xe0c36d8a79003a 0xfa44028dcf1022) (w 0x1cc407a83ef07c6 0xe3c2778493022a 0x1caa398c8170262 0x2a2a398c7311842)) (q (w 0xf0c29548058ae2 0x15845c783b48787 0x4c4402872f1372 0x13fc39086e91262) (w 0x261425f8dcf088a 0xe3c1f781270926 0x204409883e307d2 0x1d9a1dac7310dfa))) (q (q (w 0x264450489b90b4a 0x1b744988131071e 0x2baa27fc33506d2 0x31745dc82f900ba) (w 0x1b4634b86d10276 0x3d448a86050ebd 0x4c41c784bf0926 0x1cc437e83351022)) (q (w 0x153a3b3c3b50e56 0x26e42d2872f0ae2 0x2016098838f0c62 0x373a40bc0f50da1) (w 0x205c248849514ca 0x20143c4878d12ee 0x1d9c27f82a70546 0xed439583350dd2)))) (q (q (q (w 0xe3c1f783830db6 0x204409883e307d2 0xed645487310dfa 0xfbc1f483e3046a) (w 0x45424842358262 0xf8c1da8d61071e 0x8d409883ef07d2 0x32c06b866c846b)) (q (w 0x153c14a83a4876b 0x27d445442958aaa 0xfa4313838f052a 0x367a27fc5cf0262) (w 0x180c37b84450ac2 0xf8c1f483ef05ae 0x13fe27f872f0262 0x373c1c784dd0ec5))) (q (q (w 0xfbc1f183e909fe 0x33ea27fc8a90262 0x13fc37e873189de 0xfbc1f48235178e) (w 0xb3a27fc13107c6 0x13fc4544763897e 0x1d9e149822689ff 0x1dba402c60317ed)) (q (w 0x13fe27f8c050db6 0x1b6e2228ba50e19 0xfbc1f183e909fd 0xfa440285630262) (w 0x22a409883ef07c6 0x13840e3800a89ff 0x1c36269870489c3 0x5ea3b7c6491825))))) (q (q (q (q (w 0x201622f846b1476 0x30e2fb85f50185 0x3bc38e48118c3a 0x45c38e481781ce) (w 0x3b45ee48d1821a 0x117c1c5890a9203 0x2a8456882e88717 0x26f448b8e4a922b)) (q (w 0x253622f8aa2926f 0x25bc483869108d5 0x18402e83e68d23 0x25ae03489ea87cf) (w 0x2ba4c2c3b71805 0x1c8a213c0b7084e 0xacc5894991926e 0x131421b8b30932f))) (q (q (w 0x153c217848a93b7 0x1460288224885f 0x254a112c5930c49 0x2ccc0be49538376) (w 0x17fc5ad49eb82ee 0x131c60849f38bf2 0x18bc6c2884293eb 0x187a504c6131316)) (q (w 0xa7c1bf832d1d72 0x1686309858b0b42 0x209a51dc891104d 0x113c5e54a65808a) (w 0x16946974a6988aa 0x294e4298a529543 0x209c5298c8b1095 0x215a529c603109e)))) (q (q (q (w 0x18ea51dca531476 0x39475f463b9526 0x1d642fa8c2e94a7 0x162c549c5d91276) (w 0x2bae14c8256956f 0x268a57dc9770e75 0x249430d85f71c9a 0x1c8c390896f1262)) (q (w 0x2b7428082a70546 0x255c26489e50ac2 0x18a4abc4450b4e 0x348a578c44715e2) (w 0x47c6344b31824e 0x200a599c48f024a 0x29a23a1c6d70e86 0x134e288851709a6))) (q (q (w 0x12cc0bc84b51795 0x3282269c1d709a6 0x62441348038ca6 0x31b259dc64514d3) (w 0x136c59d848b0e0a 0x209a401c4951006 0x112463b4b3b9962 0x162c2d081e10f32)) (q (w 0x21442ad8b3b10ae 0x1844301884f0ca6 0x28825b1c653092a 0x209c301884f10a6) (w 0x28865b1884b10a2 0x17cc2f8827515d5 0x82c1264aeb861e 0xf0c4a2424d8a8a)))))) (q (q (q (q (q (w 0x1dd43bd89e10e6e 0x158c54c43c38a32 0x2ae622c8ab88a8b 0xdfc1968adb16f9) (w 0x29ca5bec61316c7 0x18244b785890e46 0x29ce1cb861308d6 0x724403cac5100d)) (q (w 0x117c42584990f72 0x16945be81a314e6 0x180c4278cbf072e 0x19442bb8611058e) (w 0x2b1661c870094e7 0x213c390893114d5 0x111430982cf09f2 0x2b1c535884e971f))) (q (q (w 0x1c8c39089171262 0x2e0a12ac61304aa 0x162410487350416 0x157c2f885f30b4a) (w 0x7bc6c342098a32 0x24f45c1c73914d7 0x18e43b1884e9743 0x2b9c6ed47638c06)) (q (w 0x2f762b68cbe978f 0x2f9e2c5855d17d1 0x2a925fbc45f186d 0x2a9642c8647069a) (w 0x209a518ca3109f1 0x2a945898a91055a 0x2a9642c86470ff6 0x26a2601c4ef12c1)))) (q (q (q (w 0x3054605856d080a 0x301632387fb0b72 0x21260e888490b6d 0x151455b85a50ec5) (w 0x180c4d3884f088a 0x1c1c02c8ba08ec7 0x157c3dc8ccf113e 0x166442884990a32)) (q (w 0x269c3b18857180a 0x21343238603109e 0x216455287d91006 0x157c5f04763904e) (w 0x180c022884f0a8a 0x2164401c82710a6 0x209a3b1c7631096 0x1d0c3c4489f8b32))) (q (q (w 0x1c0a3a1c62d0f1e 0x2dc2381c4bf098e 0x180c42c4aa58ca2 0x2dc61228eac956f) (w 0x2e8655b8563109d 0x15c465f85a504a1 0x213c2c5885b0c26 0x2b1c1e1893a84a3)) (q (w 0x1de41e1c58b0c26 0x216c427825110a2 0x173c41388590ec6 0x94642c86031742) (w 0x215c25cc6510971 0x94642c882704a2 0x21442c485df1021 0xb1c3288bdd0bd6))))) (q (q (q (q (w 0x201c3ec45df8aee 0x16945be8a910392 0x212c24c87b90bbe 0x1fec4298045072e) (w 0x1944128876310b6 0x216455b884f058e 0x180c4ef885084a3 0x2a443ec45df939a)) (q (w 0x213c2af885114e6 0x1d8c42d87fb0c06 0x216432882c704a2 0xc842de85a284a3) (w 0xad458943219626 0x94441345eb96c2 0x37e4411862c84a3 0x151449d47798c26))) (q (q (w 0x184c2228b8f0c52 0x94442b884710ee 0x216c19c88590676 0x130c5c743398ec6) (w 0x292c4bf433b90b2 0x16b62d6843b0992 0x215c2d6833b0671 0xce63b1885b04a2)) (q (w 0x1dfc3bc8ac7109d 0x184c38089d51262 0x16b62fd89fc8677 0x162c2b18a97158e) (w 0x1de2314c84f134e 0xcec30986291932 0x216c12888570672 0x210a19cc8590ec6)))) (q (q (q (w 0x215a19cc3391776 0x212c263825104aa 0x21643b1885b0672 0x9562d2897e84a3) (w 0xce65ab89970eb5 0x2884329849514d1 0x1d8c42d8251109a 0x158c532433b90b2)) (q (w 0x1d6e4298603109e 0x215c19d884b10b2 0x3fc55c88948ef3 0x210c3ec8a3f15d6) (w 0xb1c3e68ea906fe 0x1fec4d388270616 0x212c0e68a3b0f72 0x194c3bc856d0676))) (q (q (w 0x21643b1885b1442 0x21643018251109a 0xbae175850084a3 0x199a19dca8318c9) (w 0x38a3b1c06100ba 0x29fc320403f807e 0x1e9e10f87a68ef3 0x1f360da892f0f71)) (q (w 0x2652403c1dd1b85 0x208e2d389e11262 0x318233fc67f00c9 0x13b45e5493b97c6) (w 0x47c3af499589ce 0x72404d8024932f 0xe9c29f40258566 0x84a159c5fb0916))))))) (q (q (q (q (q (q (w 0x23420840418082 0x159e2b389848427 0x2b522d9c5b30c5d 0x10dc27c462f80ce) (w 0xe2423549858992 0x48418340d781ae 0x1c164d4870493bf 0x2f5c2a185971439)) (q (w 0x245c4f08be9072a 0x157c3918721120e 0x2cf43ac49a98a32 0x157c3b8858b13fb) (w 0x28860da8c10943b 0x8c24cbc125132d 0x28fe10f856f1ae2 0x217a532c0970165))) (q (q (w 0x2fa4297839b18a2 0x1a7448386f10e5a 0x14642af86950d32 0x101c206850e8737) (w 0x162c2b18a92881b 0xa6614c83a48d33 0x169c2ae89fd0bb5 0x217e0e28d6e8bb7)) (q (w 0xbe017840b0719 0xa321c6c1151285 0x4e2146c30f04ce 0x34c3f1413995de) (w 0x14d42da440b8f86 0x250e0398b008b6b 0x15c424c8605194d 0x1bfe27f86fe93fb)))) (q (q (q (w 0x2072111c3bb0445 0x15a441f41318262 0x37c56845698ad6 0x291c3f1456b948e) (w 0x291c3f8481d9096 0x29bc50d898a94d3 0x9fc1fc89a29437 0x2f5c1b583650c4a)) (q (w 0xf94279427f97f2 0x44436143f987c2 0x1b0e0eb898e89e7 0x4a409088e51609) (w 0x35e06b84728243 0x23961b1825f0c3d 0xa1e47d828712fd 0x263e0e3849b0cb5))) (q (q (w 0xbf2538ca7108dd 0xd4622f80ff06a2 0x4c2539c1590339 0x32dc0984a7f95d2) (w 0x234608d88d09507 0x1e2a497c4e7125d 0x71467e478b839e 0x2ade3238e009527)) (q (w 0xfc24a1c5771285 0xedc21743f19a22 0x2ae61468aea885f 0x397a568c57f15ad) (w 0x15845a54ad58262 0x24ce32a893295af 0x1a424edc3a913b5 0x1c51f4691872e))))) (q (q (q (q (w 0x1261228048947f 0x31ea574c1b315e1 0x17340004aeb97a6 0x9fe5e9827e8003) (w 0x189449b85891135 0x27aa44dc9170722 0x2a8a13bc40f04ee 0x138c3b7440f93e6)) (q (w 0x2bc600486fe93e7 0x16ca580c15b02ae 0x37943aa83df0996 0x2cf630a86208b67) (w 0x4f409d80fb1d35 0x30741ef8763027b 0x3a6c3f64b4b8992 0x4f4030805d0cde))) (q (q (w 0x6d407f8c90827b 0x17240f18a5c8fdb 0x8c6d1866d05a6 0x40c080896f08d6) (w 0x13ec61b8c910e46 0x9b40194b7d88be 0x100c20089eb02fa 0x2f8612d852c9743)) (q (w 0x38425f1c0ef03c9 0x4643a94be9825a 0x12cc60f4c05821e 0x1565e780549827) (w 0x14f429d8c8719e5 0x14f622c8c308a77 0x13a44d8c1bb1361 0x30760ee8e64982b)))) (q (q (q (w 0x276260fc11502a1 0x12cc2584c2581ea 0xf241254c2d82b6 0x2d863288b608793) (w 0x32fa3bcc15b0ef1 0x13a431e4c2f8b72 0x30c60e184f289d3 0x11b423084630709)) (q (w 0x43c5c64c3588e6 0x17ec54b4b8d892e 0x28b42804c39872a 0x3422516c4fb0982) (w 0x310e2c88c3f8d7e 0x188431285f50c2a 0x31760da850098a3 0x2fca304c5950c11))) (q (q (w 0x184c61d4bf38752 0x155c2a9885b0b4a 0x1c3c3c3847d074e 0x11aa2abc251108a) (w 0x82c2ab896f134e 0x16122abc84301fe 0xb642424c61898e 0x25dc6338a2c98db)) (q (w 0x1a3c372820d18cf 0x6d407f82a31c3a 0x3fc63386e4841b 0x28b4368872498cf) (w 0x6d463688ed0d6e 0x2114421820d01fe 0x836429884704a2 0x1b74370803918cd)))))) (q (q (q (q (q (w 0x211c42981b5041a 0x210c07f8251108a 0x83629a87728073 0x244c4868b1f05f1) (w 0x14e43c78c3a8d6f 0x14ec17e83510dae 0x14e619a80ff08be 0x16cc1d78e9b1325)) (q (w 0x1b5436b89bb0f1e 0x155a29dc6130d9e 0x14ec17e820b150a 0x215c2bb8847074e) (w 0x133419a80ff08be 0x184c29c88510b0a 0x211442980451086 0xb64462453b84a2))) (q (q (w 0x239417c85b31876 0x1dd436b89bb0f1a 0x1c5c3878a4d0dba 0x14ec23e86b706a2) (w 0x161419a84cd0a72 0x117c3ad88470c26 0x9444228853008a 0x210c51d87b901fe)) (q (w 0x1d6c4f9885686a3 0xf2a29cc35110b6 0x1acc35a8667076a 0xb6c16c82f111ca) (w 0x84410785370db2 0x151a16cc91712de 0xbec19685fd1542 0x17e40f442db85fa)))) (q (q (q (w 0x14e442882db05b2 0x1b9c36b869d0e8a 0x33cc38b870f0e26 0x1d6c42b864f108e) (w 0x2114429804508be 0x28ec3dc80ff04a2 0x7a61a8885b1086 0x215c1068b5110a1)) (q (w 0xd4442d81e90eb6 0x11d442980450bbe 0x836161827283d3 0x212a0f4c1e9104d) (w 0x333a139c1e91676 0x1e6426987d90cf2 0x180c427858b0fc2 0x28ec3dc8251108a))) (q (q (w 0x215c0f4884b092a 0xed435a41e984e6 0x18a454d8bd48587 0xb66301884f0c26) (w 0x191442d827310ae 0x265c24741e983d2 0xb6e25f8a4484e7 0x3192178c4e70f99)) (q (w 0xd461f58b510782 0xc1a88b2110b5 0x2134128884505e2 0xb6c24743b583d2) (w 0xbc43098335132e 0x7a44268251108a 0x216c382835085b7 0xb6e1f283b505b6))))) (q (q (q (q (w 0xe9c30186db109d 0xbc60f4884d18ca 0x215c17882d910b5 0x4543dc42d985b6) (w 0x1c0c2488a45036a 0xcd430983e10782 0x7a44268251108a 0x2ca41cd8b4a85b7)) (q (w 0x279444a89a90196 0x1ee41d381b51442 0x34e407a81150916 0x213419a884710a6) (w 0x104c128884503d2 0x269c16d8bcb132a 0xb644288603109e 0xedc38142db8006))) (q (q (w 0x4f2178c1e9109a 0x1a521a8c70b0d3a 0x1ee41cdc13d15b6 0xf7c4d3848f022a) (w 0xfd4301884710a6 0x12fc26482f10012 0xcd416c89e5148a 0x21140f4884d0c26)) (q (w 0x3a4216cc2db04a2 0x6bc3dc87d9022a 0x213416c82db836a 0xb66128884503d2) (w 0x213412882db1089 0x19b418442db83d2 0x340c09d80cb00ba 0x29e439686e70d3a)))) (q (q (q (w 0xf842df8a808197 0x122c1e080f30c06 0x15dc5a886430006 0x123c07a80cb10ae) (w 0x214c27789b70f72 0x21341288845108e 0xb6442d801703d2 0x49c65242d985b6)) (q (w 0xb6442180031662 0x375c214812085b3 0xb64094875f160a 0x12fc1d3848a8243) (w 0x9ca16dc2cf0db6 0xbc6277827385b2 0x6dc3dc8dc30f31 0xcd452281a3036a))) (q (q (w 0x1224178885b0c26 0x7a44268251108a 0x9cc25f81211086 0x4844cb84908243) (w 0xfac25b412185b2 0x484413427387c2 0xb6630189a68243 0x5ec42889cd104d)) (q (w 0x6d453c8725143e 0x4844258251108a 0x7a4426844505b2 0x21dc677417b90ae) (w 0x211c0da8333065e 0x6d407f8ced13b6 0x94442281e9109a 0x5ec42180398072)))))))) (q (q (q (q (q (q (q (w 0x48442581e9109a 0x25c427d417b90ae 0x216c22f84c708d6 0x94442281b50b32) (w 0x48442581e9109a 0x5ee413817b05b2 0x19dc3ec81bb0cb5 0x9444228613098e)) (q (w 0x212c02c817b0f72 0xbc60f4884d0242 0x212c42985450089 0x227c42b88270242) (w 0x210c178830990b6 0xbc4179830885e3 0x48442581e9109a 0xc260d78c8285e3))) (q (q (w 0xfa1dac1af167d 0x11ac23688fd073e 0x117c52a896f1432 0x211450487870f12) (w 0x131c0bd87b904a2 0x48442581e9109a 0x11142b18904807f 0x216c22f889f10ae)) (q (w 0xbc442782d9007e 0x7a442681211096 0x17dc517403f8c06 0x227c42d417b8e46) (w 0x94442281af13ea 0x2134090884b007e 0xc2454c412183d2 0x944422812110ae)))) (q (q (q (w 0xfe01f81e9109a 0x11ac23d802301c5 0x1e244b78a19125a 0x23dc12c89350f0e) (w 0xebc1d483ad0226 0x295433b8b8f1086 0x211430984c705e6 0x7a4426812d04a2)) (q (w 0xfc24c884b08be 0x4864e6884281c7 0x243423583c514dd 0x13e4391872112de) (w 0x200c42d42d988be 0xfc24c884b01c6 0x2134177803881c7 0x484413403983d2))) (q (q (w 0x2d4442b80390243 0x48201cc84b0f72 0x212c01c885b18c2 0x21140f4884d0f72) (w 0x95465f403984a2 0x215c390856d1262 0x21340da8b8f09f6 0x486128884503d2)) (q (w 0x1d7a12ac7231651 0x3b0c4ef82bd1bb2 0x15b43fd8127043e 0x4f609e83de85e3) (w 0x1e3c3c3869d18b6 0x211c42988431876 0x21140f4884d036a 0x209a1d7c61304a2))))) (q (q (q (q (w 0x16941d7822305e2 0x320c42b856d197e 0x13241288845036a 0x21343dc81210986) (w 0xe442d8a9903d2 0x348c2438d728243 0xa8c1998e1c85e3 0x740658a2b0d66)) (q (w 0x2f5c39686e71016 0x6d453c8723122e 0x209c17888430197 0x2d4442b8c83109e) (w 0x211c42980390242 0x21343dc81b5007e 0xe6128884503d2 0x2134090c1b51905))) (q (q (w 0xbc6128884503d2 0x29f201cc0e30071 0x182c5a385cb01e6 0x3a041aa83250c1a) (w 0xc963138127060a 0x210a12acc5b04a9 0x130c1ef83250736 0x95460884bf0992)) (q (w 0x269c24f8c8310ae 0xfc42388530ff6 0x213407187b9036a 0x213c128884503d2) (w 0xeac570403f8072 0x11944ba4325886e 0x25bc06b439b8982 0x3174450872300ba)))) (q (q (q (w 0xb24104405d836a 0x111c3cc88270aee 0x190c192805d086a 0xbc442b89a704aa) (w 0x6d4429803f10b6 0x7a442680e30f72 0x213c2af8251108a 0xe6301803910a2)) (q (w 0x271201fc5ab15b9 0x6dc639405d81d6 0x38e13f850081af 0x8a20f4c3330485) (w 0xe442c4209808e 0x13e216804e8073 0x2a128c5331161 0x2bc203845b0846))) (q (q (w 0x2e04b8067016a 0x19441bd891b06fd 0xbc630288ba84ff 0x3a92192c7f90071) (w 0x37c67a43af89be 0x9be1378038878b 0x1d321e5c6070071 0x2c4a1f2c9a30546)) (q (w 0x17dc51943498692 0x1404391896f14b6 0x10a62f58a908847 0x1c22216c10b0dfd) (w 0x1b2c67a44658c26 0xa44114447b8e16 0x12260df87d68523 0x30b225bc4c717ed)))))) (q (q (q (q (q (w 0x139424744d389ae 0x217c549842c89bf 0x2f92273c2ed03fe 0x2a241b14537981e) (w 0x14ee4c884fa8a73 0x1eda2a2c6690f9d 0xe8400445478cd2 0x103e20787d68743)) (q (w 0x384a2abc5f90c3d 0x135431e45858856 0x16ce0e089ea8b33 0xa6424386350c21) (w 0x1544691842b00f6 0x87c2b883030ed6 0x21e44be887c8533 0x2042215c881110a))) (q (q (w 0x158c54a85cb9536 0x177e2c584991c8e 0x219c2ef8c1710c5 0xa6443786050c06) (w 0x2d6c5a287da8bbf 0x181e16d88628bd7 0x2f543ba89311b2e 0x21cc4328cbf0b4a)) (q (w 0x15c40c486470ca6 0xa64437860310ce 0xac303460b8bbe 0x180c433886b0ac6) (w 0xa6443285df10de 0x391c55e846e8c0f 0x3f607e82d488df 0x11bc60e80c716b9)))) (q (q (q (w 0x14ac3b885fb0f36 0x1df44c087370eba 0x21cc55e8bd50ef6 0x184430286450b16) (w 0x180c43385630ae2 0x177c305885d0c0e 0x145a14cc29910de 0xa6441442d588aa)) (q (w 0x1ce43bf8bf08a2f 0x2d62295c70713aa 0x177e5ea877b1302 0x156c1cb852b16b1) (w 0x177c42086450c22 0x162c14c8c8b1062 0x1e5c1cb86ee8a57 0x54c3d0805900da))) (q (q (w 0x37c3eb81d31d7e 0xa643db852b018e 0x181401c452b8a2e 0x20aa295c52b0c0f) (w 0x145c29582991c4e 0x180c41a82990f6e 0x126c3db452b8532 0x14ae14c852b0c17)) (q (w 0x18362ff85f70fa9 0x162c2b1839719d1 0x155e2ab82e48c3f 0x1c2c4ea86cb0efe) (w 0x364306861e8c53 0xa6441a861f8b16 0x14ae303852b0c06 0x172e2c585cb199d))))) (q (q (q (q (w 0xe431ac56b0fad 0x14ac41e465b8c0a 0x33ec478452b8532 0x20f233bc4bf098e) (w 0x12fc61146798532 0x180c41a82cf0db6 0x145e33c85170532 0x204438883970b59)) (q (w 0x1b427f46d18b16 0x5340a98caf021a 0x131c2228a308db7 0x20c2377c6131162) (w 0xa643018835182e 0x14ac41985170cf2 0x28fc54542998532 0x18c3d2851b024e))) (q (q (w 0x1f1472888550d2a 0x277c6f582df101a 0x22fc4e6821f0ada 0xa6443288330c06) (w 0x21ec3d38aa480c7 0xa642b6883300c6 0x2a02031c60710ca 0x145e70983e1089a)) (q (w 0x193c2b686030a9e 0x145a28dc29916e6 0x2228bc64f0b0a 0x20aa295c4b50966) (w 0x16240d385f30596 0x144c295840f0fae 0x23f40d18459097e 0x1a7448681370272)))) (q (q (q (w 0x2d6422f870b0e02 0x20d43db883101b2 0x146c24a85bb139a 0x181401c8bcf16e6) (w 0x3d42b6864f0c06 0x4aa09cc2990006 0x4e441488911962 0x1600180050532)) (q (w 0x29c2095c0530a2d 0x391c314802b0a4e 0x2af423780510072 0x21ac5b9812b0c0a) (w 0x15b422f860310ce 0x14603188630532 0x1446ae811f0e55 0x18c14c856d000a))) (q (q (w 0x1460318299179e 0x2dcc24a807b198d 0x18c14c800500a2 0x3645628b58800b) (w 0x169441887b7106a 0x210428d832d0c26 0x12546918b81060a 0x1543018b7316a2)) (q (w 0x18c3028039000a 0x2f6c07e40058532 0xe4435817f10ba 0x6943cd40518c26) (w 0xc8455c87db08b2 0x1ff40d1837f0702 0x12c466f87da80f7 0x140c0248e2b168a))))))) (q (q (q (q (q (q (w 0x1ff422684530a0e 0x16242f54049858e 0x1ff42f885f30b7a 0x144163807b0092) (w 0x1a7436586a11262 0x2d6438587010dce 0x32c4431861308be 0x391c4148b7307ba)) (q (w 0x180c43385350072 0x15b43278005025a 0x12630280630532 0x1243dd88911051) (w 0x1614c8063000a 0x31c0a9849910c5 0x11cc03981c308be 0x15e44c0879b152e))) (q (q (w 0x2b6c31087230ef6 0x1f6a024c3970c26 0x16f443185b70ce2 0x18145ee84990072) (w 0x21743288189058e 0x1eec1ee86130092 0x1ff400282990a6a 0x126414860310ce)) (q (w 0xe4028c6131565 0xa6429a860507ba 0x126024860310ce 0x15b402487a70c21) (w 0x365c41840638532 0x210452f87751262 0x32fc2d28b5100c6 0x1ee14c856d000a)))) (q (q (q (w 0xe430884990a8d 0xa64031856d0c0a 0xedc2a9406380f6 0x2734024407b8b76) (w 0x1408d80ac81fb 0x280c02440ad8092 0x2b60248e19015a 0x283a095c0fd1061)) (q (w 0x18145654139942a 0x2cc402442cb8f6e 0x2b6056812b0596 0x2b43018d6d1069) (w 0x2b423a80fc8257 0x19a401c40ad8256 0x37644fb40fd8c0a 0x178c420821f1a46))) (q (q (w 0x12407e87d3197e 0x190c05680050ada 0xb8a002c29900c6 0x1dfc01586250a4e) (w 0x2a5c38589d50d96 0x23ac30188d70093 0x1401c82d308be 0x622031c8bd0c0a)) (q (w 0x2a8c3f940ad8ca6 0xa6625681748257 0x322c031c0631081 0x1f4c30f8a3c87bb) (w 0x28f21eec3dd081f 0x11be465806305b6 0x158c2c580c316f5 0x232c222860311ae))))) (q (q (q (q (w 0x126423743dd87ba 0x13d4237c6690fa6 0xc411a44ad80c6 0x30744b582411bea) (w 0x12542b8807303ba 0x1ebc25688cb081e 0xa7c42080630552 0x125405643dd87ba)) (q (w 0xf74444846f015b 0x2a521eec84100c6 0x12643e980d919ee 0x18c3018aa511ae) (w 0x25ea207c00505a6 0x1c8c2bc87af00e6 0x274456d87f3018e 0x12643018785148e))) (q (q (w 0x103c44486690fa6 0x210400282d300c6 0x1b22031c3dd11e2 0x1f4c06c890b03da) (w 0x232c30188910f0a 0x21041ee88f100c6 0x38a031c607000a 0x335c2d141ed967a)) (q (w 0xf762b682450b7a 0x1a6c48b86e517f1 0xcbc636440f8d2a 0x127c02589ce88df) (w 0x25bc49684f5174a 0x11d429a8a7f0e46 0x181432381890c06 0x111413484f8895b)))) (q (q (q (w 0x2542256c4ad0963 0xb144cc80a50622 0x2c4407a882f135a 0x12c11087ef01be) (w 0x12b43e7867713fa 0x2d4465f8eb50b86 0x181430181890072 0x15c429a8a7f0c8e)) (q (w 0x238c02488d28313 0xe4169845f16a2 0x12630180050c0a 0x2f5c2c5859107c9) (w 0x28c2256c2a70c4a 0x9f45cf45038c2a 0x13bc599427d86c6 0x15442d28c3a8a2f))) (q (q (w 0x281c3ba820b1262 0xb4c28dc61314be 0x36822a3c571000a 0x8433645538416) (w 0xb9474581e30206 0x290c17d8d7705c6 0xbbc0bf86d70d96 0xbcc03141e385a6)) (q (w 0x1f0c2d1c1890b0b 0x168c00245bb800a 0x2f542b185ac8b47 0x16b638883970b16) (w 0x16f603186031162 0x16941cb84450d31 0x16f43018c6b1162 0x22e22d1c5710b46)))))) (q (q (q (q (q (w 0x6262d1818916a2 0xe5c06f8a9d14bd 0xf742db88b10fc6 0x194416386030072) (w 0x18c17988b90c0a 0x142dd85a30312 0x22ba0c4c5711506 0xba21eec7c318aa)) (q (w 0x1b2c3b289830a42 0x904385870100b2 0x1f9413680df14b6 0xc3c190843504ae) (w 0xf6c169821b1572 0xe44fe89ef0702 0x2a9432882c70c06 0x31545f488c70c0a))) (q (q (w 0x1422f85711506 0x148c17445a38c26 0x1c2c38086cb0eca 0x396c3d88b5916b6) (w 0xe022ddc03908be 0xb4c2dd81d90642 0xb1c301803907b6 0x1f143e786530c0a)) (q (w 0x142b88a830b46 0x13f42dd43218c26 0xf6c01c82d30616 0x1f1432986030c0a) (w 0x184c00285711506 0x13f6461897c8617 0x1d94174852516b9 0x18843c087750d96)))) (q (q (q (w 0x13f41ed452581be 0x18c1858c550642 0x6241ee86030ae2 0x158c09a430b8ae2) (w 0x1f1402587e4826b 0x315473e87b08643 0xc863238a830642 0x4d43e78c55118d)) (q (w 0x180c01c83db0642 0x117c1858b510c0a 0x6262b8818907ba 0x22e2185ccb50009) (w 0x294a190c7c3179e 0x33e474986ff0216 0x126c5e787ef03a6 0x1e1c5ed8b9e89fb))) (q (q (w 0x5fc59586f50dbe 0x184c22f82d305de 0x188c51b45a3866a 0x184c2d185210a3e) (w 0x146e28d80628a3f 0x13f43de87cf13e6 0xe416985710616 0xc8422f80050c0a)) (q (w 0x151c031430b8312 0x21ec30388c716a2 0x22fa185c1890616 0x22bc461860312fa) (w 0x191428d43218616 0x1416985710c22 0xc9c3e5897c89fb 0xaa290c5710c8a))))) (q (q (q (q (w 0x18c19a85810a3e 0xb4c29a845f0a42 0x1e8a28fc039000a 0x174c15480c7183a) (w 0x191403183350eda 0x15c43e183270936 0xc2c190851f000a 0x180c3f3451f8072)) (q (w 0x33e46578eb68a43 0x31c0e98ebf0c06 0xe406f8521069e 0x151c24d834e8a8f) (w 0x151c19a85d28a8f 0x151e01c800500c6 0x151c3228327069d 0xc2c19085710a3e))) (q (q (w 0x180c21543218c0a 0x62418585cf0642 0x1a9c6ed82d88617 0xbbc0bf893703ee) (w 0x21da190c9d101c2 0xd8c27c8333098a 0x175419086df0e46 0x164c2c585910bae)) (q (w 0x2f5c312802b0c2a 0xbbc0bf8bd30c42 0xc9e20a8dda8643 0x111472686ad05b2) (w 0x24346ef89810056 0x12419087750ef6 0xb4c4e8839d00c6 0x117c00282ef02fe)))) (q (q (q (w 0xc8618582d98c0e 0x18c024871118b1 0x1422f832105e6 0x22e2024c30b0312) (w 0x1b9c5a8836b0552 0x15e4590872d00c6 0x18a190c005036e 0x145a889430aa6)) (q (w 0xbec1178a368857 0x2b6c3c086cf0d96 0xb4c2fb84690c42 0x1c44586422f93a2) (w 0x52445c80f5045e 0x1e8c039842b039e 0x20744e880c70642 0x15c4002803905a6))) (q (q (w 0x624024860510f2 0xec33f40498616 0x22844e984630032 0x2117c28115ca) (w 0x295c1738281807a 0xcd436b86cb16d6 0xb643de42e785a6 0xc2c02487c30312)) (q (w 0x18c45138b6a8093 0x122c24884bf01ea 0xb9c3c74189866a 0x158c2fd8c9485b3) (w 0x1f1c2c583970d8a 0x2d44173c6030f9e 0xe416985710a36 0x2daa17dc0050c0a))))))))) (q (q (q (q (q (q (q (q (w 0x297c3c086d70502 0xbda185c3351b42 0xa0616982f90502 0x68c43042f78dae) (w 0xa7c0f7803102a6 0x1bfc0388dd9047a 0x122c24783bf021e 0x18c5a88c6b0c66)) (q (w 0x1264308800505a6 0x2dc2190c5711ab6 0xefe4f68d450a9a 0xe41af84fd0cb9) (w 0x10ae31385710c22 0x12fc67c8c05091d 0x283451487e50346 0x15441058a470c26))) (q (q (w 0x12642b882d3197e 0x11a60028321066a 0x123c25f82d90c61 0x37640f7838f021e) (w 0x178c0c4854d0472 0x10ac32784690b4a 0x18446ad8321066a 0x181401c82fb0932)) (q (w 0x12423a8571000a 0x108a0c4c35f00f2 0x7243d88791088e 0x2d8c3da81a31522) (w 0x18c2d283970c26 0x2d4401c8bdd0f8e 0x181432882c70c06 0x1ef405687c505ce)))) (q (q (q (w 0x2b0a0e4c1890092 0x4543c3814d12de 0x65a16cc32d0c5a 0x1cc37d80c11242) (w 0xb640a88b6f029a 0x353c0d181150b4a 0xe5c08a848f097e 0x21f403186130b4a)) (q (w 0x356c3018aa516a2 0x1240e48499197e 0xa520cbc1890ae2 0xb6c4424295877e) (w 0x65c14a864710fa 0x180c3088605197e 0x72424c842f0312 0x30aa0cbc0490ae2))) (q (q (w 0x322c43d42958ac6 0x1240e481970312 0x33e4602814c8313 0x1c6c3f28e211cee) (w 0x231c2c583970ac6 0x6240568aa507b6 0x180c01c8d5b032e 0x1240e484990c0a)) (q (w 0x46437f40498ae2 0x1246458832815b 0x20ca0c4c0490f6e 0x11ec5ac41978092) (w 0x2dfc14a86ec8393 0x4c43298b750f2e 0x54c02c83970b9e 0x2a8c3eb81c9018e))))) (q (q (q (q (w 0x156c0ef883108be 0x181401c82d30c22 0x6243db80050ca6 0x20f20c4c049032e) (w 0x65c0c4804916e6 0x62602481970c16 0x62414ac0491569 0xb6602487b68313)) (q (w 0x1403183351055 0x126c198828e85cf 0xc862e18d1e85f7 0x138c0e382fb1c7d) (w 0xcb432285990642 0x62402482e71066 0x12ac18642e785b2 0xc3620f8ad1142e))) (q (q (w 0xb640cb8bcf1079 0x2b424743318092 0x1b5c127814c815b 0x2b1c60c87810346) (w 0x174c06386130b16 0x180c3028039106a 0x65c00283310936 0xe3e02482d905ce)) (q (w 0x1444374852b191d 0x136c5c68d6b02f2 0x2e7c1728831018e 0x2b4c15181a30d96) (w 0x2b1c29c8c190f02 0x162c16982ef02fe 0xa8c01e8882877f 0x290c17c82e305ca)))) (q (q (q (w 0x1b5c365836311da 0xb4c177817f0dce 0xf6c3c0862487b7 0x20d42c583bf0c2e) (w 0xe430185351072 0x1424d86450c0a 0xb9c198838f00c6 0x20ac16c81970092)) (q (w 0x123a0c4c0490312 0x20aa056c0ad021e 0x229401c41978092 0x20f416d883485b3) (w 0x12424c8aa50c06 0x12441842e78312 0x16121c7c2e70663 0xe3c0c4800516a2))) (q (q (w 0xf6e71689e8877f 0xefc20fc0491079 0xf6e1ed8a0a8857 0x65c2158c17071d) (w 0xd345ba863a871f 0x71403187e70c8e 0xe41c786ef0ad6 0xefc098842b0c0a)) (q (w 0x65c17381890092 0x65e02487b70c06 0x18a173c1c30c5d 0x6240028335185e) (w 0x20f21c7c56d032e 0xcc414a8049182e 0x1e3c373827c877f 0xbbc0bf879f1b42)))))) (q (q (q (q (q (w 0x9f45a8806284fb 0x65c0c480050a6a 0x181c1c78331052a 0x32bc11a427d877e) (w 0x126464f80ed0d16 0x11943018b2c846b 0x145c25f8063066a 0x1241af8079015a)) (q (w 0x9f424c8197000a 0x12402e87d6815b 0x6240cb81af0346 0x2b43cb827d0932) (w 0x6dc13e8049022a 0x1243db81970312 0x9f2056c049107a 0x2cb460c43319402))) (q (q (w 0x18c19a86130c06 0x14024841f0662 0x1243db80ad032e 0x6340728b90815b) (w 0x123c17380b307c6 0x38fc02e8457010e 0x1ec24c892f022a 0x82c3db87970fae)) (q (w 0x9f41af80791b42 0x6dc0d1895b0ada 0x6241b1829f06ca 0x2b41c786050072) (w 0x2ce0028049032e 0xc320c4cb510159 0x18b474583f5050a 0x24c44de8e3f11f6)))) (q (q (q (w 0x1b7436f807b125e 0x2cc10588390f6e 0x62403186131b42 0x14d4302803905a6) (w 0x1402482ef02fe 0x15b42e7827d032e 0x1614a80ad071e 0x274a024c2350071)) (q (w 0xd6c0ce4063835e 0x214699407b8136 0x18e2056c07b02ea 0x3c57840b389e2) (w 0x12d443684b30313 0x6260098188831b 0x11720cbc1d705a9 0xc580817700fe))) (q (q (w 0x21ec24a887882ef 0x9f62228a32846b 0x13141d4891117e5 0xbbc0bf80ca850b) (w 0xa562b185ca8197 0x1e3430e841b0c59 0x184c177817f0efe 0x1c0449889d506da)) (q (w 0xc360d4853685ab 0xcc60df86510851 0x1be46a58a2b1255 0x1874300859508c2) (w 0xbbc0bf8613130a 0x1dfc4b787230dae 0x7c4169889313aa 0x2a5438586cb133a))))) (q (q (q (q (w 0x19a4002435b81b2 0x1fdc19840058c0e 0x122c7428a1286db 0x162c312438f89b6) (w 0x14540e984ba877f 0xf861f583e10a1a 0x106e32981df0b41 0x107e28c855d1929)) (q (w 0x1962214c11f091d 0x10ae153858f03e2 0x15ea217c45f08d5 0x117600286110c06) (w 0x304a0f4c32f03d1 0x113422e446589ae 0x138c4f382fb1c7e 0x11a624d846503a6))) (q (q (w 0x257c35880f50d6d 0x2e242ee80590eae 0xa7c3cb84490b4e 0x2a445ba855b107a) (w 0x1fdc41586110662 0x11ee0028837075a 0x12fc17d8689051d 0x11ec1f88a1b107a)) (q (w 0x119423488410c26 0x20dc1d684f50936 0x15217dc1d3000a 0x180c22e88350466) (w 0x20dc24d82fb1052 0xc1a119c2df000a 0x294c5b786ff169e 0x20f41f888290226)))) (q (q (q (w 0x1914327882b1082 0x20dc24d82330ca6 0x8ce30381d3000a 0x65a17dc49b08b9) (w 0x5e45b38e3f096a 0x44c6624179892a 0x308424f4197837a 0x836106875088cb)) (q (w 0x258218fc31f0071 0xf6c01c4469897e 0xdb61b6865a87b7 0x210223dcb651c7d) (w 0x1e5c577829f1712 0x1fdc5ba8a91140a 0xdb441e8005106e 0x3094414448b8ca6))) (q (q (w 0x122c4d98c450cfa 0x194c1b682fb0f6e 0xbee0028837075a 0x194c1b6849508b9) (w 0x2b2217dc2fb1062 0x236a245c45f01aa 0x2eec41444919496 0x130c64d8df91a96)) (q (w 0x164c2c884910992 0x1584222883118ee 0x20dc41c882d191a 0x20f417d8833000a) (w 0x9a4420449f86da 0x20dc22f89cb093e 0x20cc1b6883d000a 0x1264165449f85f6))))))) (q (q (q (q (q (q (w 0xe1224fc49f1062 0xb4c0e589cb0982 0x20a422f8285100a 0x111408a81131062) (w 0x54c07a805915da 0x274406380cf06fa 0x127c00288371072 0xe42b587d70346)) (q (w 0x20cc07e87b70c0a 0xa161b6883d05f6 0x45403687b318d1 0x2cd40028ca9071a) (w 0x169c3098c41097e 0x1441b87f71082 0x20cc1b6883d093e 0x11721bec28505f6))) (q (q (w 0x3f43db837d0c8e 0x28ca07ec36d093e 0x1e5c22588410c26 0xbec419828501fa) (w 0x18ea142c36d107a 0x3f41428647069a 0x15ac24440fd86da 0x3f607e86050072)) (q (w 0x7ce1cf81f31789 0xa1621d84c509f1 0x198a17dc1151a59 0x6fc1a684ef023e) (w 0xdb62788a86823f 0xb0e10782110585 0x1d605a875100e9 0x26cc44683cf0a01)))) (q (q (q (w 0x20fa1bec7d7025a 0x20aa1cfc837000a 0x75c0bc43cf9642 0x10ee6008e3e82f3) (w 0x18145658a010f6d 0x1226277887488bb 0x21c17387b30dd1 0x1f5c3cb805d08ae)) (q (w 0x140d181af036e 0x45424c80fd1056 0xcb42418a6c85cf 0x19a43db82e7141e) (w 0x117442080fd1056 0x94c24842e78c0e 0x2102129c44512ae 0x202c414825308ca))) (q (q (w 0x12643db81b50196 0x1441b8839105a 0x20f427a80fd1056 0x32c610882888bb) (w 0x119607e882b1072 0x2102248c4a709a1 0x94c173883d08ca 0x20e441681b51016)) (q (w 0x3f44158005106e 0x94e1fa82e7107a 0x15ac4e88e69135d 0x11743028039022a) (w 0x94c3db83f505ce 0x3d44b68b3484a7 0x25a441442e79052 0xb84131891f0396))))) (q (q (q (q (w 0x245c49b8a970c4a 0x117c41689bd12de 0x295442089d1019e 0xb860028837075a) (w 0x376c0cd8ae70c55 0x1c3c47a8d65097e 0x5d46ba822705c2 0x20e441686e902ae)) (q (w 0x21c0d1845f07ea 0x6bc3eb81b70f2e 0x21044e880e105be 0x1441b83ad14aa) (w 0x3f441582531062 0x1e5c0d18c7f09e6 0xb8607e882b036e 0x6bc3eb81a31989))) (q (q (w 0x3f441581b70f2e 0x3d459b8ab488cb 0x1441b82e108ca 0xca170c2531062) (w 0xb843034207840e 0x11960e5841485c3 0x32444148ddb05a6 0x20e441680f50226)) (q (w 0x72c193449f88be 0xc9e22f82d316fa 0x20a401a876712d1 0x39a4193849f082a) (w 0x20e4416856b13a2 0x3f44158005106e 0x20b46ed8607064f 0x21041fa84bf1072)))) (q (q (q (w 0x20dc1d6897514aa 0x20c422f82e1000a 0x13ea170c2cb04a6 0x6d409b892305ce) (w 0x25bc391870b0d3a 0x20c407e882b125a 0xfd6076803885cf 0x1b9c416890301c5)) (q (w 0xecc4ea877f0e16 0x20dc22f8701121a 0x24b44b78723000a 0x31c41880fd1056) (w 0x3b44e8803881c7 0x1edc07181af0fae 0x94c17080c705ce 0x7b2071c0fd1056))) (q (q (w 0xe407687d7035e 0x1c8c3bf83b313a2 0x25bc4ea86e7121a 0x117c496870b0e02) (w 0x20ac0028837105a 0x20a20f6c0c701fa 0x6bc09c8253879e 0xb8607e882b0fae)) (q (w 0x137c71f84eb1a41 0x1ba408c82e11082 0xe407780ed01ce 0x7b4418849913a2) (w 0x38fa076c0c701c6 0x127e26f81ed9a72 0x1cb427d84170921 0x1a5434e83f712de)))))) (q (q (q (q (q (w 0x3d444a813705d6 0x20e44168627093e 0x11d407e882b036a 0x94e093825287ef) (w 0x12341dc8cc905c1 0x94c5ef8e3f09da 0x19a401c83f71082 0x1edc0da80c701c6)) (q (w 0x94e07e882b01da 0x5be0d0816f033d 0x422170c0c705cd 0x6d427d8c37003a) (w 0x89c01a8b47115a 0x20b41778307170e 0x11d441580c7000a 0x3d43db80fd05c2))) (q (q (w 0x56c0b8843a803b 0x33240de80970332 0xcb4321863c8213 0x1f5c1e7895b1082) (w 0x20ac00e8829036a 0x89e07687b701fa 0x42404b8d4306b9 0x4263fb8cc9037a)) (q (w 0x25bc34b897706f9 0x89c36f86e10dca 0x3d456581b50212 0x20ac5748797003a) (w 0x3b43db80c701fa 0x3044420401d81c6 0x6d400e84bf09de 0x94c22e80fd1056)))) (q (q (q (w 0x7607687b705c2 0x1a54207874d1645 0x17dc2308397086e 0x2c1c44a82eb026e) (w 0x20b422e85cf003a 0x20ac0da80c71072 0x1edc170825301fa 0x10f44e9401d81da)) (q (w 0x1edc0da801d0726 0x3f441580c701da 0x24bc08a81ec803b 0x3b6165849901c6) (w 0x4261f584e50675 0x330a09bc6430c71 0x38c00288370cea 0x1ba20f6c0ed1062))) (q (q (w 0x1e5c0da87b71862 0x89e07e882b036e 0x305c1c882071069 0x99c41e89eb100a) (w 0x253c057843508a2 0x89c036807f0f16 0x20dc04e827312a6 0x20c40f684f5000a)) (q (w 0x1f5c0d1801d01da 0x1edc0db8797035e 0x81e07e882b036a 0x6760ce828d015d) (w 0x210427486430ef1 0x95c414830f073a 0x20ac00287f70cf6 0x1de2113c7d701fa))))) (q (q (q (q (w 0x94e32084e90bc2 0x12b40e58c5f0d75 0xcb41ac83631052 0x188459a85f904a6) (w 0x1dfc1d984f917ae 0x1b7c367870f0e46 0x10d42178adb13aa 0x99c01980b70722)) (q (w 0x33c113825904da 0x26c18d803913a2 0x1b403f8175033a 0x1fdc41c882d002e) (w 0x3f44158005106e 0x1f5c0ad84a50f2e 0x1ba20cec83108be 0x31fc0cc8097018a))) (q (q (w 0x6dc3cb81a3033a 0x38fc0ad81b50f6e 0x3f441581af0fae 0x3b400e80e3040e) (w 0x8c5e3419d83da 0x10bc4968e4d1aca 0x1c8c390896f121a 0xc8c056420788be)) (q (w 0xc9c32180391892 0x11143cb8ddb107a 0x20b428085791652 0x59c73487f71072) (w 0x2954420845f12ea 0x20ac0028837075a 0x44c4d840ad81fa 0x2b4103882906b2)))) (q (q (q (w 0xeb452a89751082 0x1441b8839105a 0xb2c418845f02b6 0x16fc09b40ad9c7e) (w 0x11141038500826f 0x20b45d3882916fa 0x20dc07e882b1072 0x59c09b883d000a)) (q (w 0x210459a8c10826f 0x2b441882cb026e 0x7407681ed033a 0x76303863501c6) (w 0x1fd40d785f914e9 0x1c2c3c08a9e815b 0x38c350816c81c7 0x4de191803881db))) (q (q (w 0xe20cec1f90071 0xc5c01c41ed840a 0x81618e803883f3 0xe2103c2ed0071) (w 0x3c401c422791f2 0x3a6074803881e3 0xe2073c0e70071 0x7fc01c40ef81de)) (q (w 0x94e16f832883ff 0xbfa100c2010071 0xc6c01c426785be 0xa365d5803884e7) (w 0xe2013c0270071 0x2ec401c42cb93d2 0xa7614e803885c3 0xe2173cd170071)))))))) (q (q (q (q (q (q (w 0x327c01c42eb9a3a 0xbfe345803885db 0x394218bc2df1a91 0x63c01c431b85be) (w 0xc7616f8e5a831f 0xe2191cd330071 0x38bc01c43278b82 0xcee4bc80388653)) (q (w 0xe21aecec50071 0x240401c437d9266 0xf3e16f89ea8773 0x39c21fbc5e90071) (w 0xb7c5d0440f85be 0x9de16f8276882f 0xe202ac2df00a9 0x139c01c443b97c6))) (q (q (w 0x9fe13f803888bb 0xe2246c8170071 0xb7c2d9403985e2 0xbc6468814885bf) (w 0xa3a22bc457016d 0x3ac724428f8ca6 0x127e30989fa8923 0x17e4172895d077d)) (q (w 0x12960e08ede877f 0x179a012c02504dd 0x12cc36144a789de 0x245c2ab44ad89aa) (w 0x7046d244b5937a 0x135612f8be08977 0x2f3226bc4e50c71 0x137e12487ad1766)))) (q (q (q (w 0x8e203ac45900e9 0x22e222cc2411c6e 0x1e543d144e58a96 0x309a273c561183a) (w 0x22c4274c5610a32 0x3ac24687e30c06 0x22cc44888b90006 0x20c424d8d79000a)) (q (w 0x201c3d1448d962e 0x31c25a87590ee2 0x22cc468858b09ce 0x22e4246849b000a) (w 0xefc69e448d9122 0x162c27380c70c1a 0x224445c85190936 0x218c16980051166))) (q (q (w 0x22ec4588831091a 0x249430d8618877f 0xa9c21c843f1262 0x176c48487330546) (w 0x157c28c839717d6 0xefc30342a78b4e 0x106c45c43bf9176 0x1445988311122)) (q (w 0x22ec1df88791162 0xe5c27287e28837 0x14644048e7d1122 0xf742ad80051166) (w 0x181c418812d09ea 0xefc43c841b117a 0x2a9a1dfc8bb1162 0x169c36987430e8a))))) (q (q (q (q (w 0xefa1eec33514ae 0x27421dfc8bb0c06 0x180c45d430b8616 0x181c096830a8837) (w 0x22ca21fc8791176 0x22ec246c005032a 0xbdc3ae8360896b 0x189453387810efa)) (q (w 0x7a46dd436193a2 0x1b2c17b8a3703d3 0x32ac26844e581c2 0x13e43108b3d0bea) (w 0x139439687490f02 0x27441b085910b26 0x22d425a84450ac2 0x14459812d1116))) (q (q (w 0xefc45788bb0072 0x1d541058c5686c3 0xb443d18d591286 0x1d0462f85791276) (w 0x2b6c36786ed0e46 0x27442af83970a32 0xd8445c86031162 0x222c21f803905a6)) (q (w 0x22cc43c83bf115e 0x8aa168c8bb000a 0x108a115c2a9036e 0x24521b0c1af088a) (w 0xb24120843f83de 0x37c1b088b90aee 0x3944d2871c896b 0x73c03988d105e2)))) (q (q (q (w 0x1cc25a87e3032e 0x22bc43c82d110c6 0x9420cbc8bb077e 0x25bc56d8a970722) (w 0x15e42fb85890e46 0x111c0db8a3314ce 0x2a5c458857503fa 0x1c8c45e896f1726)) (q (w 0x28cc2bc85f70c26 0xb44431880911a2 0x111c43c81b71176 0xefc45781970f46) (w 0x9440898e9084a3 0x1f8a128c2d110c6 0x6dc22382510846 0xefc45781970f46))) (q (q (w 0x65e45d860710f2 0x65a128c7391ca9 0x7bc49e42d19c4e 0x1ce45f3852f1172) (w 0xe5c2af8a950e0e 0xbc600288b30a32 0x7442db83ed13dd 0x1ffc22c43bf858e)) (q (w 0x1c1c0a3873914d6 0x1f8c06f847305e2 0xb1c3288577077e 0x157c0ca88b90072) (w 0x14640cb8809072e 0x22ec00288b31162 0x22e424688b08073 0xb4420d80390972)))))) (q (q (q (q (q (w 0x108a01cc8bb032e 0xe44184197835a 0xb4644d8ada8073 0xc041498df7033d) (w 0xbc61a282938226 0xdf21dfc55b0481 0x192c62341cd839a 0x131c2d38d4e86fb)) (q (w 0x2434263898687db 0x7441f441b9262 0x19ba246c83308b3 0x1b420b403b8076) (w 0x19144204417810e 0x54444e8cbc896b 0xfc4414811b0db6 0x180c41f40498092))) (q (q (w 0x139e21c85d889cb 0x19e03381190291 0xf02140c0d90501 0xf0624a8aff0e1a) (w 0xf42275cda7154d 0xf02278c393087a 0x30d21e0c00507d6 0x102414c43eb806a)) (q (w 0x30d214cc4bd005e 0xcd44ad4409882a 0x17dc6c882b2897b 0x14a449b42b38b4e) (w 0x13ce48b862515b6 0x12d227ec607107d 0x1e5c0e981790092 0x125430f8a1d0f6e)))) (q (q (q (w 0x1441b8835072e 0x20fc07e882b09ca 0x74419404989fa 0xe7a00ec83f0092) (w 0x12627288350abe 0x13740e084bb08f5 0xf0400e883d0c9e 0x20fc22c8833092a)) (q (w 0x3f622f8b68803b 0xf7c35787471681 0x184c26584cd0c12 0x119c41482cd1082) (w 0x3f467984791aca 0x12411983ad0f6e 0x117c4168839072e 0x20fc00288370a32))) (q (q (w 0x139441a801d1062 0x6bc566401d891a 0x20fc00e865a8093 0x22ea07ec2ad003b) (w 0x7fc103417999a2 0xab6159846c8467 0xace39d89d5199d 0x22a2166c1c30015)) (q (w 0x350400e439f92a6 0x1b1a22cc7ad0783 0x9443834425884a 0x94654a83970abe) (w 0x119e2ad8d5b0039 0x7403780691151 0x12366be801c88f7 0x9e40fec1fd0039))))) (q (q (w 0x13962b9801c896b 0x1dba10fc21f0039 0x157c5f544fd89b6 0xf4400c803a8a1b) (w 0x3ec330401987b2 0x35643a5403b81ee 0x15445cb855481ef 0xa6614c817c87b3)) (w 0x112c288c1ad0a01 0x125c0ef81e48a2b 0xa37 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,767548818549701477222871900166),(2,2040039),(4,119860593524869),(5,594278925196855526843680432263),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,1012734087889932557149410598930),(14,168),(18,515044718680813022298317660212),(19,103363288014900),(21,92915846938711),(23,1613965),(28,14362550358),(29,14351864157159685283844),(31,279805884750272094817453727776),(32,32039153918684608174850087),(34,761166618121920564),(36,4169401047209971261460),(37,77380661164101506740494489),(39,15436669071),(40,69825766793241),(42,75264524615064725870526517),(46,65287897924442826694860933),(49,3579028675657600311316),(51,7932820611758059298951),(58,4888617840696665883006955257184390),(60,12886237208),(61,9408839372927153684625),(72,544755279439118145865691381904),(73,1585320401457127453),(81,8301967182757513920662),(86,3578961118363849564180),(89,140754603065551),(94,10939588632),(95,1085495069048692902),(97,67627213717605),(101,4169441595549536411673),(107,1585320401457127441),(113,3538964),(115,84122639949876),(116,86321663205428),(118,17594132365324),(119,84122639835188),(120,86321663090740),(121,126457864577158),(123,1625835752921407494),(124,8523538452),(126,12953460911),(130,6936816843473419098913175859511300),(131,767606847874518221259964350482),(132,1148544363515281623),(143,1148536115432759443),(144,508962289740161049),(148,118209782292615),(149,9371648620261057929266),(151,2793599),(152,1966243),(154,508962288733429789),(155,103915459944500),(156,968374533721956384),(158,5679337159514505195038023350485017),(160,1477295583722520644),(183,8191210138977971642510),(187,4868323061667661521313334088073349),(188,12618689956779578343446),(189,2891859),(191,1491011),(196,131956026753228),(198,1080987620459790493),(199,7121294493398116614196),(201,436900845263912992),(202,7584145509),(203,436893147877056529),(206,95119098552372),(228,454911394811650068),(229,3800421137435417001991),(230,1085491218207752244),(241,1072088114281993257530501275686),(242,7969754636150751002757),(243,633902075796053850299794063534),(244,262473513872351470606270898180),(246,95118292983860),(249,31435797993665151767838725),(250,1315079681447600132),(251,1315106069726666756),(252,106115557187636),(254,15369347237),(255,92919806599220),(256,125905424130100),(258,106115557072948),(259,103365100077108),(260,1035927981531652233),(262,596749969941091719748711989381),(265,71334740861516989099909253),(266,3813849393540736296073494223545724861287546884),(271,15503646887),(273,1044962121572868231),(274,25502294061),(275,846769649215381556),(276,1035927981531652230),(277,34156213156237182209867793),(279,1260133677965090356504646413540273039480127504),(280,824253300950188182),(281,846769648611401780),(282,9187455935386055524416),(289,1751958533056086060),(291,972865490711019541),(293,1585336894333050960),(294,68628656838158831179352371491196559430),(295,11437661439067005837365),(296,56631627120660),(297,851282595698409525),(298,55531847393312),(299,102266259734690),(306,864775251229179968),(307,105565801119797),(308,140204444229727),(311,869298643609600052),(313,851275997957562420),(315,594282855829226870262306340917),(318,67077793390624),(319,75264524470953386689429556),(320,11437368669356427747349),(321,13208337187768711503919),(322,1585329197751656527),(323,210015244501039),(326,9445818439363969941556),(327,75263934305757314862547097),(328,1035932929870848134),(329,69521425837994450376458393),(330,62129185202201),(331,549711874340239876355876110484),(332,67707114762348976760062092),(333,131957436235919),(334,1153027618351751220),(339,2576145826757548943048333643489342),(342,63477898743232356870158308128355835924),(345,196269603790873),(347,572019281996005463),(351,869296994543485073),(353,2150190453584585946951140925186069),(357,77378373754321719448969268),(358,72543814110942078954512519),(359,62129185759326),(360,229263745523765),(362,103065612104109096442642487),(363,136354073264332),(364,107606942578406030372798516),(365,972895724596142177),(366,262462330902642123870004674578),(367,557139515682824358071186325557),(368,118208037281844),(371,1031427680103465012),(373,968358592548855860),(374,7969961801733610037300),(376,69521425851505249258569881),(377,69825498636343),(379,130869393092517703228522517),(381,972895729965277332),(383,7969714099905276977204),(388,508962289740161053),(389,4685860340027999297560),(390,7140250064340820585500923136253972),(395,85771907293237),(396,13691822215),(397,1008889885857587221),(398,85772107948053),(399,106115556941876),(400,9445881510652964102334),(401,9408623198495906701364),(402,9408924951215812640820),(403,86321730314292),(404,77380661164101506740518964),(405,725141669192409158),(408,1121528811319738525),(412,77378373722796522057474193),(413,7121204409859891691572),(414,869299743725289634),(415,837764099563708551),(416,1148524020670759074),(417,136355549839465),(420,869299744127860893),(423,136899399024664),(424,15090972416054921527321),(425,140200551743650),(429,314468810239390086480324370457),(430,6420205617060791918644),(432,508960088569323549),(438,9408771827179080302737),(446,1148550409084190895),(449,80273342496835),(450,3911115110478472429574),(451,1121479877682978840),(452,3911083585281550499844),(453,391851654179627033),(454,972895729965277320),(455,9445881510103208362199),(458,1603338648727339085),(461,436899197473046560),(462,572010484829003831),(463,74961592161353975825744004),(464,1031444175261311109),(465,15302492357),(466,1144046262788145326),(471,77380661380305079072579744),(473,12618036870511105556559),(474,436893148682518557),(476,8301741982433502363700),(478,126458200178887),(479,792726454156722281),(480,84122707067025),(481,4685981961960238669925),(482,169328482099229),(483,1121524411662205030),(484,12987079842775071121479),(485,1876020),(487,544751652071309446774061629493),(492,9408884439713376944262),(493,77380661164097658315481140),(494,314470925970277376929588224038),(495,15053020595190753755202),(496,77379554490087314971811993),(497,923326993851793540),(498,148380726276937133354443399985792811409452),(499,8376892688969767052951997208797193),(500,932334193106534532),(501,1531298097455022100),(502,4685981958111478079520),(503,986377388634980484),(504,4685981958109330333749),(505,2150170653798176453410861072367660),(506,86321931657268),(507,89620734181400),(508,1144037465621446861),(510,13429734148748914237484),(511,1878056575118319633),(514,9445818464106941358256),(516,119998431860146513969061894),(517,7895909108658213396501),(518,8302034751047588905101),(519,1013398437045379093),(522,1787965339506745350),(523,34730239759267013683386250625968807989),(524,886471457437845056170932953120),(525,15237582622516415488022),(527,62129320009796),(528,208930027216973),(529,436893147877081117),(530,38387896287281850947977286),(531,7637744768020833730696),(532,122060287959187),(533,34156213151735781605679149),(534,1080948033342980228),(535,22817726532),(536,4401753353801517744990785513848969),(541,7969754636150750879796),(543,11073396756),(545,479170744036687511012086748975743252226080),(555,72845344589573133771571336),(556,1116976830294949904),(558,41210936202299090713409494125487751220),(562,8052371654594968086557776429858837),(563,127008022519913),(564,140203907358815),(567,292766415063351318),(568,136354877808745),(573,136349240926345),(576,56631627595863),(577,12752183449),(578,2398355982999064150038),(580,1153061706769203362),(581,391829112177737745),(582,15503704247),(584,59243416400322270162124933),(591,571986293089869849),(592,9445881507354093748381),(594,8302034736750716412046),(595,1148536666665304217),(596,8782530966338704749247420566749190),(598,9408924968811823866001),(599,72845344589573134576918664),(600,12987656382698654408801),(602,8707894630471481794700),(603,572010484828733460),(604,1121528812863496361),(605,9445818456959444689053),(606,11806488217657465561117),(615,136351724019838),(616,311992929939422362203222278210),(617,15101288605),(618,13134550210374361554989),(619,1153061708313092311),(620,1148545463832207567),(623,614076596539639133972722679824),(624,1013423726082072711),(626,16175145189),(627,13577312605488510992463),(628,508963389520125981),(629,7464813136390581461053062255345711),(632,1477237858892357702),(633,27985223733),(638,1148550411634614487),(639,80273342496881),(641,53332622925904),(646,195720318345317),(648,1585320400517308433),(650,1585329197751181329),(651,1148536666665009284),(653,68010010322562233268338821),(656,136899667460124),(658,36876222449874756990025757),(664,9445818463007429484711),(669,436900844458508320),(670,72846082454832482526281868),(672,13691822217),(674,131951596798005),(691,1085494519158989007),(692,15638257893),(693,434205),(700,193520556580881),(707,8188108882),(720,77378373619194486019907685),(726,8523751525),(727,14093884496543895789647),(730,59485508672314747789346716269643661378),(740,229251731570733),(742,548888),(744,572019281593294868),(751,572019281861730324),(758,1153027618821652637),(771,2039860),(783,62129185398809),(795,77682892686552560770883719),(797,633902377990421587931786641552),(818,1769950938648330244),(819,1787965337157812228),(820,434201),(821,14352044320389790793794),(822,1823994134176776196),(824,67076048199709),(825,27984830484),(829,100616857993369),(830,56630687481876),(835,3481873),(838,3186967),(839,19647332212727234408218646),(840,229255154540580),(841,31133049881308641494245398),(843,3449113),(846,3547417),(847,2629917),(848,3547421),(851,3252517),(853,3252519),(854,1540278906819895303),(857,1783483730447679532),(858,1819512527466643500),(860,33853833920188962826453008),(863,279808000370424893023302664236),(866,7248584786),(867,13208440776058035019846),(869,3547445),(870,8117414157133615939717),(872,7584153701),(875,3547447),(876,1878068121400131634),(883,3547457),(888,3481929),(889,3514697),(891,1026900988382969956),(892,14610298737421724516418),(893,864771401797632064),(894,1143994578694602878),(895,131951194325124),(904,7584129106),(906,572010484828708881),(908,311992929976338370547801489474),(910,963850593599782998),(911,77077876473537962840424601),(916,508960088569397265),(919,1035908187637710950),(920,140204444410049),(922,1878060425221546052),(923,3449189),(924,3481957),(926,2924853),(927,31435871794170938528153608),(930,3481959),(936,7674638256168252850309),(937,1008886589873487968),(942,3481969),(945,1787965337627672585),(946,1860053722890649650),(948,1116993323170717828),(952,1657386792057839633),(955,1441187618107924505),(961,186923755388948),(962,139653278580805),(980,981897982155816976),(985,1035946675980648595),(991,9408924972660719100111),(992,1148538315932745878),(1008,508962287592349713),(1014,29319919505398866802827289),(1018,549492485215731741),(1024,508960090515759126),(1026,508963388580823108),(1029,62126769414176),(1031,4685909895567288541209),(1032,208914457886821),(1033,2398355982999265476630),(1036,17114603713),(1037,38387564205356125449076774),(1039,1153045212618424485),(1041,124826276857169123924820030),(1042,684627416702812213),(1053,881501563393400308432514744324),(1060,77380661164105355031191705),(1066,229254952820761),(1071,74961665921328464109158548),(1072,2398315447853504561184),(1096,1121528813467279513),(1098,306262368525139988),(1099,1013428675696337044),(1100,306262368525123592),(1102,7969961814377993674887),(1104,3837359660480470450184),(1108,136349240836228),(1115,1720444884026400827),(1132,7181353014),(1140,13577312602189103489072),(1146,1540287703718486098),(1149,210015244501054),(1150,188022797295638),(1151,6383316631413488566420),(1155,3416421),(1158,3383639),(1159,9408663684156731105303),(1161,3383607),(1162,3557064724),(1163,3416445),(1164,3121505),(1166,572016532814282784),(1167,762601289780493551067883257862),(1168,131401304367238),(1171,13577312605488242360365),(1172,1477237858758156356),(1174,22817726484),(1176,3383679),(1179,27984830500),(1180,3121521),(1181,886458763716739102561779728391),(1183,779215654804922503),(1184,106115691282594),(1186,13208364209916567396422),(1187,2892061),(1188,9408839379524223475862),(1189,1535794549719973938),(1190,47832312987677),(1193,999920074092650643),(1194,3137889),(1196,7121289985950399873177),(1197,1441205211435089949),(1201,140754602877121),(1202,1117016417478754461),(1203,106115690905654),(1204,140200014823574),(1206,17114259606),(1207,3416405),(1209,972861642084778017),(1211,3514721),(1215,210015244632158),(1216,3449173),(1218,193522570109007),(1220,210015244632126),(1221,14093884496543291547703),(1222,572004986733994039),(1223,1121520014555553928),(1228,869296994543542434),(1229,8191061518541202309262),(1231,14130714927699797540944),(1232,124825649627337670324174870),(1233,262470492037476332793191841836),(1237,12282150975),(1238,1153061705292841113),(1242,59848580340445931772117127),(1244,14093884491596093440062),(1246,3416373),(1247,3579060193707361017881),(1248,2793781),(1249,2924885),(1251,1035913683047718933),(1252,86321730322579),(1253,4169428084752600719442),(1256,434196),(1257,436893148883714068),(1258,3514709),(1259,169880049975316),(1260,12953510038),(1262,1783520567308533806),(1263,118209782268051),(1264,3383655),(1265,2941285),(1271,9445818439365110866080),(1272,186922815430681),(1273,140203907670241),(1274,69825498636320),(1276,2398355982999265525792),(1279,2531450),(1282,9445881507352281366685),(1288,7969714102104837128325),(1290,14429904959),(1291,2271904730338006202848682145497134),(1294,4169428086949878964241),(1295,3449161),(1297,4169432588350617026568),(1298,32644834516288610958344200),(1301,14647012062339038109700),(1304,67076719624272),(1305,67076719509536),(1306,194068164886560),(1308,118210252169369),(1312,508962289740283936),(1314,4686022487209387999264),(1316,725161460133134404),(1318,3514711),(1319,12101573076290661130248),(1320,3375226),(1322,69825498636358),(1324,22818234450),(1325,186922480082973),(1326,436900845264027680),(1327,3113087),(1328,572010484829143110),(1329,125357211033664),(1330,7674638256168252833927),(1331,59380138115104),(1332,136349911261234),(1335,188022797295686),(1337,8191210155471317213326),(1339,68007870329103000978653317),(1340,193521630584864),(1341,436900846740176918),(1347,8191286718314249896081),(1350,208915397484589),(1351,124830114018639879542071318),(1352,1153027619291414685),(1353,869287647083921543),(1354,22817841172),(1355,22817841234),(1359,25504153620),(1364,1860040527677186103),(1365,572010484829044756),(1366,1585329197751148561),(1367,2793594),(1368,2398355981899552555040),(1371,1148554809076883639),(1373,56825896815999337094086789),(1374,125356539945014),(1375,1540300897656692758),(1376,1535784652907249672),(1377,22818234436),(1379,208915397484645),(1383,23958863980),(1386,77380661375799826956157078),(1387,15237582624166085582910),(1388,193520556818509),(1389,3416132),(1390,34156213156237183216386080),(1391,3209981195944173182996),(1393,7010586963373066010711),(1395,14647106643980540108804),(1396,436884899660726289),(1397,14611532850162588565536),(1401,186930197839892),(1402,864776896871931929),(1403,1220661),(1404,869298094457880736),(1405,2924897),(1406,113260906021007),(1408,8855365009064546492550),(1409,228706002673696),(1412,140203706245310),(1413,22818627666),(1414,136903559774294),(1415,169881325158420),(1417,869298643609600157),(1418,2398292919958219440136),(1420,572013784035155988),(1421,140754602959038),(1422,8523497492),(1424,69823350890528),(1426,8486204919017993150497),(1427,38387564200843730533793814),(1428,193520556679200),(1431,51082871952001190483689488),(1435,56631627538454),(1436,5838905373),(1438,3113051),(1441,136905304703076),(1444,1612345298226176038),(1446,314470321470415540720478142508),(1449,1657456611449176161),(1450,72544035543912610829885504),(1451,77378373722804218773110941),(1452,186923755429908),(1453,549498533670461469),(1454,59380272234516),(1455,7159948112750666827515162131636233),(1456,9187564022333042868384),(1461,11437553318590417379350),(1462,12282282007),(1463,972865490711134341),(1467,140200686051494),(1468,1080981565830127687),(1472,127005875159175),(1473,1914120558321901666),(1474,7674638256168252801159),(1475,12282355862),(1477,13208364209916567396390),(1481,1148518521837469846),(1482,72846082459336082153635976),(1484,140200686051478),(1485,702640713217089569),(1486,9445746381770133438626),(1489,140754602934335),(1490,27985322085),(1491,17114259609),(1492,4401748402645823513273701432918152),(1494,9445881505701738938530),(1495,118208037290131),(1498,572010485298741280),(1499,1396163717401862163),(1500,1396149973036507155),(1501,14429986999),(1502,136353871831094),(1503,1585336894333083680),(1504,140754602877111),(1505,136354408882380),(1508,62870636594536924620849285),(1512,972861642218995745),(1513,3113067),(1514,208915733028965),(1515,3113019),(1516,136353871487108),(1519,120411020517526),(1523,1603343596663906372),(1524,106113677860960),(1525,1603340847951962213),(1526,519972560299795235629690440237428496515116),(1527,1441221704109482016),(1530,12101532540045589946385),(1531,436900846740176916),(1533,77078171625947843949756606),(1534,945851479941213921694813511790),(1535,972895727079120967),(1537,140203907539137),(1539,1116971878934913049),(1540,9408924967160811716770),(1541,9408924972108614082722),(1542,7261652348774667755357265938145318),(1544,69825498693664),(1546,9408825870374407446678),(1547,7584129111),(1549,122408425186410819356295234),(1551,972895727750684808),(1552,17114521783),(1556,122060220317767),(1560,84122572824711),(1561,1000287590675131504844381454358),(1562,1531282152656896006),(1564,1603468391300767821),(1566,1153058409375604951),(1567,487303126885849985666127102890797844348972),(1569,487303126987264511075916461711395916300332),(1570,463918594066161684),(1573,6493974569610130817159),(1574,762605220375885837396548403206),(1575,74961665921328464109158536),(1576,7708202048611754884175983838445612),(1577,140203706212542),(1578,1121523865665151129),(1583,11437445232199360462895),(1585,136349105725449),(1591,193521630584926),(1592,4501491996077509025817),(1596,68010157747887788702957702),(1600,9150557926050648621188),(1601,62129185759264),(1602,3210012722242485690388),(1605,15101255833),(1606,572019281996030039),(1608,3579091736498884837398),(1609,4538408008819061309486),(1610,508963939276308548),(1611,999917878961954969),(1614,436900844458475549),(1617,14020034462705770840110),(1618,1035946675980648582),(1620,118757524643975),(1621,1612350795918622799),(1622,77379554359468629844836509),(1625,1148550409084076185),(1626,45083668160541),(1632,69825901371479),(1634,5903665252851260727429),(1639,186923754954777),(1641,9445881502955711504567),(1646,463926292459585556),(1648,1148554809076883646),(1654,436899197472735254),(1656,62128917159968),(1658,169328482099220),(1661,140204444467393),(1663,104466222637203),(1664,1153061708514443439),(1669,136355548799063),(1674,14315015698960621871108),(1677,972895727079465095),(1683,136904230862944),(1685,9445881516148374446233),(1686,972883632652992660),(1687,1153061708313141438),(1696,761192459732680849),(1698,1144046262788145329),(1699,77077876473537963310186646),(1702,886453928013460644046087569431),(1703,572017632325910560),(1704,13577312605488242237457),(1705,999917878962151559),(1706,1121514517668503687),(1708,1842008535035191302),(1714,1540287703248683030),(1716,1153061706366836926),(1719,74961665921310322167300244),(1727,136349710737540),(1728,69825498636310),(1729,14093884491596093464663),(1731,1603338648727339044),(1733,131951059804241),(1734,140203236507823),(1735,1008890439305035872),(1738,9445746381771072995481),(1740,16644243509),(1741,1873554624288948232),(1742,47832447229977),(1746,77380144799411770892746909),(1750,7748766888976957276835357435682910),(1753,1121524411662123108),(1754,1116979029519540358),(1760,262470492037476332792856092678),(1763,1080989269927657559),(1766,140204377038901),(1768,1116979029653635204),(1769,12101532540046865457220),(1773,119687567288493311217205314),(1774,1008906931979452512),(1775,227056332455986),(1776,1143998428126150782),(1777,262470492037444807595464499206),(1780,7305658333200229924999),(1783,1148550411634647206),(1784,118209782268057),(1785,27985223762),(1791,12752183459),(1795,7969961814378463568008),(1798,1315079681447600149),(1799,968361891083747464),(1800,106113677393944),(1802,3416191),(1803,69823350890544),(1808,869283249036984348),(1811,12953510041),(1829,208927879241764),(1831,53175367061162517162098536425369780230),(1833,1117016417277452433),(1834,13134550211474074664996),(1840,88520954478620),(1841,88520953921552),(1847,17114259479),(1849,6494042131851214160008),(1851,8264848494286016135264),(1853,783720904035377307),(1856,105015642783906),(1859,6715263423305535332406),(1862,1013398437112283152),(1868,77379554359466430687420578),(1871,1121528813937500376),(1873,5645379301272461942805),(1875,549700692219197857197966205078),(1884,1715941284600668222),(1885,1335348),(1886,15033172020),(1887,9187491944945446731924),(1888,136351724003460),(1889,100616857993366),(1892,136349912072213),(1893,1035927981732978822),(1894,594281345004011761899538546821),(1896,23958691922),(1899,15200626083974682779665),(1902,9482747976646218530880),(1904,8264843973640401379381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4a039c0730039 0xe140dc84410152 0x132c23b86a30df2 0x2dac356898b15ce) (w 0x1c3c3c3836506c6 0x385436f86cf0dda 0x19c422f80e1019e 0x27444c682f30c26)) (q (w 0x6e64cf862c8153 0x2a1a220c56f0039 0x346c0a744778386 0x3bc17d451f8232) (w 0x14a60ff801c85f7 0x72295c2410039 0x1264464452f8466 0x7217dc03905f6))) (q (q (w 0xe407782fb0a36 0x146e30388a885f7 0xbb624b81df05da 0x3af229bc19d0039) (w 0xbb601c82fb05da 0x54417dc06b0039 0x151e2ba801c8a73 0x72110c2210039)) (q (w 0x355446442018402 0x14e22a5c2ed0072 0x4642a581df092e 0x2052176c03905da) (w 0x2e0c3834539817a 0x2c1b7819e8a97 0x714707400b812e 0x2e0ed800a8a9b)))) (q (q (q (w 0x4b41fb83f50675 0xcee2d688d483b7 0x1ae5b7806b0dfd 0x35043d684470a21) (w 0x1dec4c08a95018e 0xe5c56d86210e46 0xf2c46a81150c26 0x181c47981db0fe2)) (q (w 0xa720edc2ed0072 0x46c5c3400b8016 0xe5c22389d285db 0x43c08c88a887ef) (w 0x260439b82d88233 0x76e0ed801c85b3 0xf2c288c19511a9 0x208460488ef11be))) (q (q (w 0x722a9c607040a 0x13bc2a94237846e 0x86e10d801c8aa7 0x9bc2a985c518a5) (w 0x181c41082050682 0x237a2a9c03903b6 0x119e348855f08ce 0x2084192c1c50649)) (q (w 0x162c40845578c0e 0xd0c1cb82d90ef6 0x1eb216cc8ef11aa 0x140425f81ad0016) (w 0x111441084f518de 0xb62005c7f111de 0x154c2ab86070796 0x3bc29741db83b6))))) (q (q (q (q (w 0x147e28f803885b3 0x81c46a81ef08cd 0x15e4391801d05ce 0x23244438c310f5a) (w 0x76c01c851f092e 0xfe46bf819e85cf 0x76c23a8025041a 0x9bc04d81f9063e)) (q (w 0x71441082cb0cae 0x23cc38a81da804b 0x28c2106c31f0fe2 0x8343d68025086a) (w 0x208410289410c26 0x23cc0ed84c709ea 0x11741638958804b 0x7ac0ed8475033a))) (q (q (w 0x2662106c01d040e 0x25044ac86ff19fe 0x7ac0ce82331526 0xbcc437419d840e) (w 0x6760ce801c8467 0x81c0f58b610419 0x6740e681c5033a 0xd0a0cec20703d6)) (q (w 0x239c02281eb8796 0x740ed86550ca6 0x8144108e98841b 0x74106860703f2) (w 0x2084194420d833a 0xafc31d42cb838a 0xd044d68371056a 0x7e4102882104de)))) (q (q (q (w 0xad630382cb033a 0x328a15fc9990039 0xdfa165c625050a 0x4b47088941057e) (w 0x173c09881f9040a 0xbcc74341f9833a 0xafe30984c71462 0x1acc2628ae71921)) (q (w 0x324c2c9892d0046 0x299c4b78adb0c2e 0x112c0d687231466 0x21cc3f987af0a2a) (w 0x117c0fc82bf11d6 0xc7c0ed812d0b9a 0x4c4137827b056a 0x4c414e819d0b9e))) (q (q (w 0x9446440238b9e 0x23c411988c6804b 0x1429c894104fe 0x8140ed812d004a) (w 0x8c15a820d033a 0x10ec2164023838a 0x67401183751a5a 0x7fc12041319526)) (q (w 0x6b608581430dfe 0x6b46a08d8b1461 0x7454981310c1e 0x184c26380250ca2) (w 0xdcc10681db0c4e 0x112012c19d0046 0x3b7447588f10ac2 0xd7c00286470ca2)))))) (q (q (q (q (q (w 0x239c02241ad83b6 0x11d424e813083f3 0xefa098c20d03b6 0x3784022807103fe) (w 0x217c098864b11d6 0x8340ed8475035a 0x740ce802306e6 0x11400e4025804a)) (q (w 0x23044638561008b 0x8c0ed80050ca2 0x232410680251186 0x72011c20d004a) (w 0x674012cebb031e 0x278412640238046 0x63e194801c8263 0x77c09680bd0c9a))) (q (q (w 0x31542ad8044833b 0x67447988eb03b6 0x6b6448801c833b 0x720ffc8e30089) (w 0x156c0ff82058972 0x7fe0ed8c550936 0x2f40ff81cd11dd 0x133416a41ff825a)) (q (w 0x21c415b8a590996 0x76c011845f0b4e 0x181c713819d03fe 0x1d745a98044833b) (w 0x15842e7892d0e0e 0x7fc461804483ff 0x6740ed80c70ac2 0xa344a040458046)))) (q (q (q (w 0x231c0e281ff84fe 0x2f401180c71556 0x1141d6819d025a 0x2f40c7420d83b6) (w 0x23c20c7c1c5025a 0x8340e2818f03fe 0x63e022812d017a 0x191c4638aab11e1)) (q (w 0x1141d6818f0ca2 0x76c0ce8023018e 0x22a4192800a808b 0x2c64479867d01ea) (w 0x31c496896f0e46 0x8c07383f501de 0x1140ed812d017a 0x2e0ce80451192))) (q (q (w 0x1160f588210399 0x32ca05ec3c91555 0x232405e88f31816 0x25bc39181eb008a) (w 0x31c41088df125a 0x2e0ed800b0046 0x76c00581f90039 0x34ac00e400b8c0e)) (q (w 0x1425888dd0047 0x11b44b787230c8e 0x11600580df08be 0x233409a83c70039) (w 0x1144608c550c06 0x11622f80050016 0x1fa405ec04b0039 0x191c0968539008a))))) (q (q (q (q (w 0x9a44e54045800a 0x25320c7c04508be 0x27bc469419d85a6 0x120400e86470c06) (w 0xd340e28ce1097e 0x1f9a0c7c18f008a 0x1429c86030096 0x5020edc647025a)) (q (w 0x180c147855b157a 0xf1443281df18aa 0x1bc447a84bf156e 0x1c0438386cb121a) (w 0x2c06f846d0e16 0x63c02283ad08be 0x2f605e87e48283 0x22441cb8be70fdd))) (q (q (w 0x2f400e804b03b6 0x191c09680050a72 0x12fc47a870f120e 0x1140c7814119f6) (w 0x389c3ed404588be 0x2f62f6801c8097 0x12c09680050a72 0x1fcc2d087e68097)) (q (w 0xfb43f741418fd2 0x74471087e90fe6 0x2434082418f8346 0x2954222824b0e42) (w 0x131c2e880cf01c2 0xa4a082c45f025a 0x158425f802b12ce 0x3b7447588731396)))) (q (q (q (w 0x117c005835f020a 0x1140258651031e 0xeb45304105800a 0x1408288f111ba) (w 0x12c328804508be 0xac25f82f0820b 0x144608561056e 0x194c32888c71186)) (q (w 0x63c08288651196 0x1402586530ca2 0x37c07c404b808a 0x63e005804b020b) (w 0x238430184e911ad 0x12c0228005031e 0x3d402a418f8016 0x238447888730cfa))) (q (q (w 0x63c08280051196 0x12c00580df008a 0x16d42ca8bea80ab 0x180c26088d70abe) (w 0x278409685cd11ea 0x23841d987070e72 0x144ea877f14be 0x296c380890d008a)) (q (w 0x15422f800b0096 0x2f5c2b08c5080ab 0x297c4708055044a 0x1c044ea89e10efe) (w 0x4b42e6804b14b6 0x11422f800b000a 0x1584015801c8097 0x1560228c8d11d6))))))) (q (q (q (q (q (q (w 0x1402a82f311c1 0x4aa02ac04b008a 0x15417988f10662 0x117c09680050a72) (w 0x2c02582d3008a 0x2c0ce804a80ab 0x4ac05e87f28257 0x1429c88cb0ca6)) (q (w 0x2f602a8045025a 0x37c49685191295 0x4ae22f87ef11a6 0x17b409586710281) (w 0x11409680050a72 0x2fa4309800b05a6 0x194c0258055017a 0x11662a85751122))) (q (q (w 0x36cc09a85ed0fd1 0x194c448804511ba 0x1429c800b18aa 0x231a022c45f025a) (w 0x2304198802b0ac2 0x11477088c3000a 0x2c09680050a72 0x7405e861300aa)) (q (w 0xe424c82048057 0x1ecc03540458056 0x140e28115071a 0x43c3d9404b8932) (w 0x7202ac499000a 0x11401580390096 0x1160f2801c8057 0x22a2025c23d0039)))) (q (q (q (w 0x33141fa82e100ce 0x25c6e84067822a 0x2f6160827880d7 0x9ca095c1a91465) (w 0x5066ff8303042e 0x2e9c0c7c6070fa1 0x20cc0a08226833b 0x76e3f28ddd06b2)) (q (w 0x89c37f86491635 0x47400e83590282 0x69c4b681db0246 0x1fc20a0c19d036a) (w 0x6740d381410c0e 0x6761ac848c8283 0x520edc4010065 0xc1a00ac753035e))) (q (q (w 0x7ae08981e5808e 0x1eb404b89b50039 0x7ac4c787f10356 0x13845c08c8b077a) (w 0x181c16b41eb8226 0x39c1f183e907de 0x7e6096807901de 0x126c3f881ab08b1)) (q (w 0x44c0f581f9112e 0x7b476141eb86be 0xee44e481e51152 0x4b403c81131d7e) (w 0x7ae0f583f506be 0x2e6c3d281ab0fc9 0x1b40148b8706ba 0x1e40d180ef0292))))) (q (q (q (q (w 0x44c0f5835f025a 0x7944e487528053 0x1e9203cc3f50292 0x1e43f281ab0782) (w 0x7ac0d181130052 0x79607c88ae8357 0x794094c1290039 0x6ac06380e7002a)) (q (w 0x5040d188cb00f2 0x1e6014811303d6 0x1fc424c8b190fc5 0x545c08ca90fd2) (w 0xfd40738b9b0fe6 0x44c0f58141018e 0x7200ac1af0052 0x6dc0d782ef165e))) (q (q (w 0x35ba014c079002a 0x181c01487ad00ce 0x68c03c81b7002a 0x52200ac11303d6) (w 0x24fc00e402980e6 0x29dc0ba40679d02 0x63a013c07f004e 0x1e600a8ebd036a)) (q (w 0x113c22a818d02ed 0x3c403f87510a7a 0x1d437f41418136 0x48c10b828b0282) (w 0xd54181809b023a 0x9e078802680eb 0x9cc01386071d81 0x540d180751d76)))) (q (q (q (w 0x540c7402780f2 0x6c430387ac80eb 0x9e013807580ea 0x22a203cc21d0039) (w 0x208474081ed064e 0x19c1824141860a 0x1d430388210282 0x69c3e84027804e)) (q (w 0x9c30380678fe2 0x73c6624015802a 0x1d611d801c804f 0x354a0a0c5770039) (w 0x73c02e417589da 0x63e32483ae80bb 0x12420d3c11d1391 0xd2c1be406d80da))) (q (q (w 0x7963268a048357 0x2fea0eac1d50671 0x15fc50b41eb800a 0x7ce07081f283f3) (w 0x32120a3c1470861 0x97c1f241ff81b2 0x606c8000841b 0x7210ec2d31865)) (q (w 0xaec00e42278572 0x8ee15e801c8467 0x720fdc1fb0039 0xb1c00e423d858a) (w 0x92e164801c8483 0x72126c2b10039 0x1c400e425f855e 0x1be037801c80e3)))))) (q (q (q (q (q (w 0x72034c0690039 0x86400e4217842e 0x80e101801c8433 0x72116c22d0039) (w 0x8fc00e42398472 0x35606a830c803b 0x2b6a11fc21f0aa9 0x31c21f4269872e)) (q (w 0x1cc0e181530a56 0x25dc2bc87a90496 0x1bf43038a5f0efe 0xac37d86110c86) (w 0xfbc1f1814107d2 0x1d4c09680050a72 0x9be37f88a9035a 0x130413dc4f10b69))) (q (q (w 0x12043768741098a 0x180c37b855f04d2 0x126438e83ad14aa 0xe0c0d6875304de) (w 0x1439786ff09fe 0x30f2137c8251152 0x87c180427f8c9e 0x1c041f38d9a8517)) (q (w 0x193c0a08610851b 0xa4e137851a851f 0x1fc12581d71729 0x8ec0fe8074855f) (w 0x1c44ef82928563 0x8cc03780b6856b 0x87c4b442b98102 0xaf612584568577)))) (q (q (q (w 0xd4c0c381371575 0x21fa09bc0f10302 0x60600287c90056 0x61e11d824d04ad) (w 0x6ec08a84ef1a8d 0x1b2c3bf8e4a857f 0x2dda160c70b13aa 0x13942f942c5843e)) (q (w 0x293a163c2410caa 0xb1a164c7ad18c6 0x139a163c4530b36 0x2db454742d58b52) (w 0x80c11c42f1843e 0xc960728292861b 0xc92193c07302a1 0x46c0a8814d113a))) (q (q (w 0x434149432596de 0x5740624117822e 0xca610f8df082bb 0x2ff425f820b1819) (w 0x169c4f089311b5a 0x26e45ff88228673 0x92c25743419262 0xad610f82b48697)) (q (w 0x434183820b0e7d 0x16417d80710ea6 0x14460855f075a 0x231c0a0804a86ab) (w 0x1ce45a48be70416 0x7bc380870713c2 0x53c0638cdd0f06 0x2cdc22f839701ea))))) (q (q (q (q (w 0x22fc1aa80051182 0xbec73b43598c06 0x1121aec14d02a2 0xd740888d8f1cee) (w 0x181c65a87e51cc2 0x1161ac886508be 0xd662958ecb0095 0x44c0888d8f0406)) (q (w 0x50c59b88bf0a8e 0x11400288c101ea 0xdc611d852a86bb 0x275c67a43758282) (w 0x2d244f18be686fb 0x231c30188bf072e 0x82c11482fb06ea 0xe0e12280051182))) (q (q (w 0xe360a0823b0471 0x29bc4748b3d0e31 0x245c48687610842 0x1bb437586f312de) (w 0x1e94154844907ae 0x230c447805900e6 0x144608561075a 0x28721d7c02b10f6)) (q (w 0x22fc3d283b9872e 0x12c11b85470466 0xe0c1c688c7075e 0x14460862712da) (w 0xef61ae802b10f6 0xe344638ad714a1 0x23044328383066a 0x184c015887b000a)))) (q (q (q (w 0x206a1c1c3bd1196 0xd54693438d8ac2 0xcb41c688c706ea 0xe0c183820b0906) (w 0x23041d683bd1196 0x2a21aac35d000a 0x78c3a44383866a 0x180c45f86071692)) (q (w 0x219400288c11186 0x21ec406820b0cf6 0x22fa1c6c3550056 0x3a8c2a38cf5161e) (w 0xfc41d743bd8096 0xac43d80051182 0x51c1a988ca875f 0x8e414f824d1c2e))) (q (q (w 0x55c1d788c70282 0xef417d80730ea6 0x21ec4068cb50fca 0xd74022845f0056) (w 0x116303838d06aa 0xe34022823110c9 0x1161ae880d06aa 0x361a0a3c30710c9)) (q (w 0xb8c28c855f0e7a 0x14dc0fe82d3117e 0xcfc149423183de 0x66c0cf815702b2) (w 0xd4c05488ca867f 0x29bc25f833f065a 0x1f9473086c1121a 0x223c1698cb505c6)))))))) (q (q (q (q (q (q (q (w 0x21ec09688c3101a 0x1446083ad0056 0x3b446c340a988be 0x80445f85190abe) (w 0x1446082310152 0x1140f7835d08be 0x3a8c66e88be8153 0x19ec29b81fd0403)) (q (w 0x2a44328147045a 0x2304406804503de 0x1161ae845f000a 0x7bc29482030401) (w 0xd7422f80051182 0x19ea054c04500e2 0x305c693414786ea 0x1c44068147118e))) (q (q (w 0x371a0a3c0a9008a 0x51c1ac81410a8e 0x11400180710152 0x80c0254045800a) (w 0x11602288c88153 0x51e10f84410039 0x2622100c0691895 0xfca116c3370b62)) (q (w 0x18b44a2897f0506 0x8c63098519169a 0x2b3c2cb81f10a59 0x9041bc41f18b2e) (w 0x14dc2954283868e 0x11e10c804704ae 0x2fe220821b017d 0x2400780130525)))) (q (q (q (w 0x3e0c385ee8013 0x13942ce823b0be5 0x86622683e08027 0x8da0f0c1e107b5) (w 0x8f41bf42e383fa 0xd560ef8380866f 0x9ba023c0470471 0x14aa137c2fb00e2)) (q (w 0xa2135c26b04e2 0x1144574271818e 0x8601081e886b3 0x1c7a1aec39115b5) (w 0x2640c4437589c6 0x26653280b5010e 0x26422a844f0311 0x62626d8d468133))) (q (q (w 0x220e3c1c706e9 0x34149409d813a 0xafa003c011000e 0x19344b1400d869a) (w 0xdd60e88a108023 0x2216acc4d05a9 0xdb60e18c1506da 0x18921b8c53706e1)) (q (w 0xde659e86f90b22 0xe064b78917153d 0x7641bf80fd1959 0xd661ac87c4871b) (w 0x15541ec8053060d 0xdda029c21f0ad2 0x42c13743af83a2 0x136400443bd82a6))))) (q (q (q (q (w 0xefe2dc864b09ae 0x2da1e0c2db10f9 0xf1e0de80850466 0xf2603981cf1c1d) (w 0x1104126821b0039 0x110420283be849b 0xefe120864b0b72 0x88403481251bd1)) (q (w 0x46c5cc43d98776 0x351a1edcbc10cbe 0xff431243e1822a 0x1f1a1f1c91715b6) (w 0x1bfa1f2c87d0016 0x5221f4c06900de 0x27405a43ed8236 0x2204ec1bd095e))) (q (q (w 0x92c257809d08a2 0x66c0ab826e813b 0x51e125814687df 0x6ec0398499183d) (w 0x2141a9833e87e7 0x307a1fcc00700fe 0x6f404e43fd8376 0x101608d89aa8803)) (q (w 0x2332210c4e511a9 0xfcc3d5442d8c06 0x398c0a843f38f9e 0x13bc6c64431822a) (w 0x30c401382928877 0x244c1278340804f 0x1154004424f866a 0x12541474341889e)))) (q (q (q (w 0x26403f8292851f 0x1fe1f481d7084e 0x1fc05b80870011 0x1fe1f481d71ca6) (w 0x63c32484bb0011 0x1cc1a540878382 0x63e08d83248133 0x2c20eec1dd064d)) (q (w 0x39ca058c04f01e6 0x169c0dc40f384be 0x1d8c515813a8373 0xa4c6a2830c8277) (w 0x88c4ef8551076e 0x88e2b4821f047e 0x1c5ab82270679 0x27c1d28558847f))) (q (q (w 0x8841dd80570142 0x2c0a02bcdb5028a 0x13ac4d1425f8ce6 0x27843ae8cab0d7e) (w 0x17d430a86170b26 0x28cc53387210e4e 0x239c2228a7919e2 0x6a412f430d914e)) (q (w 0x19ac68a816c84bf 0x1324350843d088e 0x30443c08a330986 0x33d20b6ca5f0c26) (w 0x39ec048432593fe 0xec461a4091800e 0x27844c0853f1956 0x17ec3ba877b0b4e)))))) (q (q (q (q (q (w 0x2c7452f88df08e2 0x23bc47388f30446 0xc9e2b587f08447 0x250212bc00704ad) (w 0x1c548433d800e 0x9ce00382728697 0x2e721d2c0071625 0x1c5d643b7800e)) (q (w 0xa5e0038296887f 0xc8a225c0071d01 0x1c7534323800e 0x79600381e4889b) (w 0xd4a0eac00703a9 0x1c28b4353800e 0xd260038348889f 0xcc2228c0070911))) (q (q (w 0x1c14e4331800e 0x73600381cc853b 0xe3219fc007067d 0x1c424438d800e) (w 0x61e003818688a7 0x3a023c007008d 0x1c0f0400f800e 0x4de003813683c3)) (q (w 0x14aa003c0071725 0xa4222ac5330a82 0x23541bf82230ad2 0x68c31385ad0cae) (w 0x7bc11b852b0846 0x366403980df122a 0x11140cb87ad047a 0x592111c8c911de)))) (q (q (q (w 0x152406083111612 0xd341f0819b06ee 0x45425f822311e6 0x14ac11b854d059a) (w 0x7bc039823d18de 0x24543d681a30e46 0x37c0cb84230702 0x1fc422288871b32)) (q (w 0x12f2060c8ef1192 0x23220b2c24f0dba 0x3043f888ef06c2 0x88e10f83068183) (w 0x304148cc8b1b31 0x1cc0cb87ac8183 0x13942a1852b079a 0x17ec46a82110762))) (q (q (w 0x11cc52d8a95186a 0x1d040f78981130a 0xe0448a877b0e46 0x3664473824114be) (w 0x1fc406f88870182 0xb3646f88711192 0x30432580231b31 0x8e16688f3110e)) (q (w 0x57c19e8bc30341 0x16742cd80a504ae 0xd410d807304de 0x8e429585670a66) (w 0x118446a8391070a 0x11cc4c281ef08c6 0x37c48a846d152a 0x1dfc4c08977022a))))) (q (q (q (q (w 0x11044798a5f0ef6 0x36644738241077e 0x232444380c10fe2 0x322c4438bbb0046) (w 0xb4c53440239b32 0x98400f816c814b 0x239c47980ed122a 0x30606f81af114e)) (q (w 0x5a434184ab0cd5 0x111c00f86a100fa 0x3274071843d086e 0x96421180ed122a) (w 0x6bc45388e7000e 0x46c46480c101be 0x1fc401180a510e2 0x1f0416b401f9b32))) (q (q (w 0x2bc05b804f0806 0x7e148801e8047 0x55c249804f1335 0xcf41bd404f822a) (w 0x3f411383a500fb 0x7c0e886570696 0x21c2052c8871b32 0x23cc09684750616)) (q (w 0x3ae452f40c19b32 0x23bc6cc80c1080a 0x30605288f311be 0x239c06383eb1b69) (w 0x534072826e81c7 0x9bc1ba40e582a2 0x43e072810f0232 0x7c6cc800d110d)))) (q (q (q (w 0x62c14b400d8182 0x80401180af1b6a 0x1eb41fc8233084e 0xd4c027826f0e52) (w 0xafc08a84ef065a 0x23bc00f8d990376 0x36464800d0182 0x8e2d789551309)) (q (w 0x1eb425f84471461 0x15341378073009e 0x18843bd898101c6 0x366400f86130046) (w 0x74408740c191be 0x114a087cd99003e 0x90406088f30c96 0x306443801f1b32))) (q (q (w 0x12fc1f6804f04dd 0x24c44c088fb01c6 0x21c43ba877b080a 0x184c1858a5f0046) (w 0x7c09684750376 0x366446f88f30182 0x24dc27981e881c7 0x1cb439182f70b92)) (q (w 0x5a64e880e105a6 0xfe43e082010161 0x13bc4a48187013a 0x31c1f688708163) (w 0x15e4391838102d2 0x13c13780b10f5a 0x11d40dd811509de 0x30400f812d11ce))))))) (q (q (q (q (q (q (w 0x52a027cd9901c6 0x13bc214826f15ee 0x7c6cc81bb022a 0x2324027800c8163) (w 0x13e0878886801b 0xeba006c2910019 0x5cc060c33f044e 0x66c137854d01d6)) (q (w 0x744277834d023e 0x124a071cd99003e 0x15a42aa410f8776 0x43c25f82cf11aa) (w 0x221a087c3bb0442 0xa62071c0a501c6 0x3b342e2802f074a 0x47e2b482030a9e))) (q (q (w 0x47c46a83430da1 0x4fc0a18119090e 0x13c0e880a501c6 0x3400f8d99110e) (w 0xcd439440a591de 0x1cc15a87ad10e2 0x38e0068d9905f6 0x6ec00680570291)) (q (w 0x23cc0718d99003e 0x15e46488ef014a 0xcd439483d90f59 0x63c0a588711b6a) (w 0x23cc02b81bb01c6 0x23bc006801f1b32 0x366202bc8c9014a 0xe7a071c01f0376)))) (q (q (q (w 0x109c22d84170806 0x36d411983f9078e 0x320c0f48860823f 0xb4c0db82a90e52) (w 0x1eb4039811e82db 0x9644e880e102da 0x13bc1ed843f10e2 0x15c00f88e70876)) (q (w 0x2941af865f01c6 0x23244778d99021e 0x15e6cc8115001a 0x5146da82210039) (w 0x5245d7826e814b 0x221c12080a503a2 0x7c0068441009e 0x13e6cc81151b32))) (q (q (w 0x4b423a830b11e5 0x341948871009e 0x5a42bc40a59b32 0x159401b80f681c7) (w 0x1bb417e83d107a6 0xe8c1ae851d0d9e 0x1b3c14040f78722 0x3da087c9d109e6)) (q (w 0x37bc29983a70416 0x1f0413a826d086a 0x2745d483c711aa 0xdb4196810f00e6) (w 0x38c3d6809907f2 0x61c12b89d1018e 0x2942778949017e 0x239c45384750376))))) (q (q (q (q (w 0x173c29a801f025a 0x21c4464804f0882 0x366400680570652 0x13cc16888d4801b) (w 0x3405880a4803f 0xa446cc811500ae 0x6fc113807c801b 0x1d74493404f8696)) (q (w 0x1f6560847280af 0x143e48195069d 0x26633487cf001a 0xe5c23989c317cd) (w 0x29648b8378813b 0x6e2058c12f1529 0x23644758881066a 0x102071c57d0b06))) (q (q (w 0x93c5c586c7116e 0x1c8415189e11262 0x169c215850115ba 0x15842b188cc8083) (w 0x24dc010836481ef 0x1cb439186e70ce6 0x2a52010c80b0a02 0x169c1e1412f8636)) (q (w 0x21f4444887f02d3 0x36404e416d81ee 0x76411f838c82e7 0x5ce0b9887c8317) (w 0x1220c7c645071d 0xe5c1fe87e9138e 0x4b40028181119a 0x53a024c6030932)))) (q (q (q (w 0x298c08a81511492 0x59411584308343 0x2f420b2c5a7066a 0x5944338041022a) (w 0x11d402480e30342 0x9bc301802b0932 0x2332020c44500aa 0x25bc4f08931055a)) (q (w 0x274c3918721072e 0x53c0d180c70a02 0x14020811b1c0e 0x15413786030932) (w 0xb6c46b4041888a 0x10630184990082 0x381c64b81830905 0x23c4442830b10de))) (q (q (w 0x1974308855b0082 0xac24c812d08ea 0x3404c805504de 0x24a41d584248083) (w 0x163454b83890bee 0xa9c37587010422 0xcd412783dd03e6 0xe5c28c856105a6)) (q (w 0x53c3808ac28093 0x124432811b0672 0x22fc4658561072e 0x230c46088c710f6) (w 0xac24c80050082 0x9bc301812d0b9a 0x106006809900aa 0x274401080c712e5)))))) (q (q (q (q (q (w 0xcaa024c445119e 0x4542538151074e 0xe0439140498092 0x53c0d180c70a02) (w 0xb6c433811b1c0e 0x180c22283c10092 0x1264015805504de 0x15ac1f987ee8093)) (q (w 0xe5c56d87230af2 0xac024888511a6 0x22fa024c603025a 0x12446088c7032a) (w 0x3430180050082 0x3a340a940418132 0x2d743b88525018e 0x32543ac85fd0bf6))) (q (q (w 0x184c1cb8ba50b16 0x12607b88e1119a 0x38e46b8785083d 0x219c3ba811b0671) (w 0x38c0b483f114be 0x12607b816d0092 0xcd467a893b0001 0x263c437400185a6)) (q (w 0x1b5c36589e10002 0x146431087810eea 0x221446986130abe 0x11d402488dd11e2) (w 0x9bc301802b000a 0x1040c7849900aa 0x2640068499000a 0x127c19887e88003)))) (q (q (q (w 0x140c088e110fe 0xcc43f3404185a6 0x1f1c43e88d7093e 0x1fac1ad404985a6) (w 0x1ec204cc2d3093e 0xf1204cc0990ad6 0x2643f98a951382 0x904328834b063a)) (q (w 0x22041ad88888133 0x12428c80990f7a 0x3400080410c06 0x219c18e80b08083) (w 0x19445dd834b10e6 0x14443e40498482 0x10402487bd1112 0x10600680010c06))) (q (q (w 0x162411c853103cd 0x1ce472a850d03de 0x4bc2af83970e0e 0x194424a88bf1182) (w 0x5040028241040a 0x8d474f887a8093 0x11d430180410092 0x10600680010282)) (q (w 0x12611c82090a55 0x14ac21a805900f9 0x1e742c4824b0be6 0x1bc439c8bf50a1a) (w 0x2a54128870703de 0x180c43e8a630abe 0x1cc43de887f01b2 0x1463218141000a))))) (q (q (q (q (w 0x14642af854b0091 0x23040d58cd3025e 0x8143018495117e 0x190c0a080050482) (w 0x8d41c7887a80fb 0x104321805100fa 0x4006800508ea 0x2fbc27b80188083)) (q (w 0x30e41188bed07be 0x260439b822d08e6 0x1b7c37687410f0e 0x8c3bd846108c6) (w 0x297c2c381f104d2 0x1f2c2e683970c26 0x143e4855f0a32 0x6413f87c48033))) (q (q (w 0x50433487d30f8e 0x104000800d0c06 0x114419789dc8033 0x24ec4e8810f082a) (w 0x173423a82d318be 0x1b3c2af85190f96 0x8e1cb8adb0e82 0x1f1c0118c210f75)) (q (w 0x143e486430c06 0x3402080190cd2 0xc5c0a740018002 0x9bc08a83fd194a) (w 0x400280550932 0xd241c64001801a 0x169c098400d809e 0x5643664019875a)))) (q (q (q (w 0x89c22682571d82 0x8e1a283a506ee 0xc32020c5c30c81 0x1042028c5610352) (w 0x1eb202ac08f0b3e 0x23bc14f82a900fe 0x1fe069832480fb 0x2660df83a506ed)) (q (w 0x318a058c1b513e9 0x1002071c0590802 0x246463740f788f6 0x3f41d2410f94be) (w 0x43a027c34b009e 0x445d812f898e 0x16ac165413191de 0x1bc448b89a10e4e))) (q (q (w 0x1641eb86ed0dd6 0x22ec1d68445114e 0x2484320414f8002 0xbec039810b033e) (w 0x91a085cd9904de 0x237c238867d029e 0x424e8d991176 0x8f43d6414f89ea)) (q (w 0xc43f8852b032e 0x54c6bf81111b6a 0x53c2b4810b02a2 0x13d424e8c1711aa) (w 0x36640e284bf088a 0x23bc00088bb069a 0x2004443813111e6 0xc600088bb11de))))))))) (q (q (q (q (q (q (q (q (w 0xa1c20e8ad903f1 0x25dc0bc847f157e 0x1dfc48689310836 0x131c4538a5f0eea) (w 0x32cc00088bb11e6 0xc46cc85cf0482 0x36044794031910e 0x23bc09788f28263)) (q (w 0x272a097c0011176 0x53e22284f902f6 0x3d425f810b189d 0x4bc1a681c50062) (w 0x221c6cc84f50002 0xea420486f88217 0x18942fb859108f2 0x25bc48b890d0c42))) (q (q (w 0x140c27c87230e42 0x229c47784450216 0x22ec018810311ce 0x9c43d6410b8002) (w 0x25dc27c844705ca 0x18843c0877f0d96 0x32cc47984c70c26 0x22ec169810b0482)) (q (w 0x3d46cc81c50002 0x4ba085c8870062 0x4143f841519732 0x904659809911e6) (w 0xd14180821702a2 0x3d4443810b10e2 0x445d8d990062 0x1dfc14283788063)))) (q (q (q (w 0x10bc56d89d50e46 0x66c02e806a8133 0xe74018405d833e 0x1ae00088bb11e6) (w 0x445d8cc111e5 0x1c40a387ac820b 0x88c390876901ae 0x366408288df05e2)) (q (w 0x21c447984c70062 0x4bc00088bb00d6 0xd9406d81e880d7 0x1b9c339893707fe) (w 0x1cb439186171346 0x15e451982a50542 0x6bc47388a7076a 0x1314260803110e2))) (q (q (w 0x35e22380011176 0x6bc22283090041 0x20e04182bc8043 0x10d413c858914cd) (w 0x20615c808103f6 0xb5c04d816304ad 0x70c23b819f0336 0x14044a3816a820b)) (q (w 0x1d44057843500ee 0x95a085c155030a 0x414085807b062a 0x70c041808106a6) (w 0xd92040c24b00e6 0xcb40aa816b0d3e 0x8040cf819900ee 0x22415e4077812e))))) (q (q (q (q (w 0x57c0b0825705ae 0x11dc0cf819b0136 0x247a041c0730386 0x241c2ad8ddb072a) (w 0x82c03a8667137a 0x7bc08186df01b6 0x2b44fc82590bea 0x1fd4558848506ca)) (q (w 0x2e4041832d06a6 0x2046bf80770526 0x99c01088ef0496 0x35c3d681c300e6) (w 0x366447388a7097e 0x6bc0b3806b06be 0x22ec018887105a6 0x78c48f40218002))) (q (q (w 0x40c17a825b0d96 0x64c29d872d0202 0x840498a7b14ba 0xb4c0d788e7114e) (w 0x445d803110e2 0x860358d99174e 0x23bc23880530685 0x1b74390844280ef)) (q (w 0xeb40cf80f51342 0x229c46f84710536 0x23bc43881bb11ce 0x12fc6cc80210fe2) (w 0x445d84c50982 0x18fc0f585a50062 0x13d432f84bf00d6 0x247a040c03106be)))) (q (q (q (w 0xf408089bd174a 0x27e440982590dbe 0x204196835306ca 0x21c4169806b114e) (w 0x445d88ef0062 0x1c3c3568414807b 0x1b41c8835d0132 0x17446a8d7f0406)) (q (w 0x127422f871113a2 0x23bc0dd88e7114e 0x13d401087f11176 0x47a02ec0011b32) (w 0x8cc10080af0322 0x1cc02e8353010a 0x12fc01e81b70f5a 0x6ec035835f09ea))) (q (q (w 0x843f8803110e2 0x40c48f40219b32 0x20042e480cf0d96 0x1c444e8872d0e46) (w 0xb4c010845f18de 0x445d88a710e2 0x1ac6cc8ba711de 0x7c27984208043)) (q (w 0x376c27d401f8042 0x1c8c3568b29082a 0x117c4e8801f0e1e 0x445d88e7114e) (w 0x3d410a402190e2 0x1b3c387814d0d5a 0x38400f80c7019e 0x229c24e845f13a2)))))) (q (q (q (q (q (w 0x427a88bb1b32 0x840d1887105a6 0x3734035401f8062 0x3e445d401f803e) (w 0x23ca010c0df0002 0x221c3f880211032 0x12d2010c01f1192 0xd2419e836f02e2)) (q (w 0xb8a018c16f0332 0xe94060833d06de 0x237a01ec04d013e 0x11242ad85690372) (w 0xcf42c484df04d6 0xf40b78031065a 0xc60758db5027e 0x15a41058b2711bd))) (q (q (w 0x24201ec52b046e 0xdcc0be808d044e 0x80c01e823d01fa 0xc40a480f51afe) (w 0x1414284895304de 0x340ef80011176 0x36640f288f30c26 0xc600f88c9110e)) (q (w 0x3946bf807106e9 0x23246cc888703be 0xc419d403d803e 0x445d845f11de) (w 0x232444381e511e6 0x86010803d003e 0x235416384e508a9 0x1b2c3b282e90a46)))) (q (q (q (w 0x2d6c52d870b0e02 0x23cc309845f01be 0x21c416980011176 0x94c13682750fe2) (w 0x9041aa8d95061e 0x23246cc80210caa 0x9046598887003e 0x13c4438d990042)) (q (w 0x232444380210caa 0x1ab448f4021803e 0x244c48689bd176e 0xb4c1b186dd0dbe) (w 0x56c03e8ba30063 0x117c56a829704b2 0xe0c47984e312a6 0x22ec47388a7025a))) (q (q (w 0x74c43880210002 0x366400f88c9064e 0x33c727403d8a3a 0x293436e82e50d5a) (w 0x1b3c36a8913137a 0x13622f82d305f2 0x35a40bb840703b5 0x35fc101804d065a)) (q (w 0x147457b803d01ea 0x254c13781d30a26 0x4b41c188f309c6 0x239c00f88c9114e) (w 0x21c401080011176 0x235201ecd99064e 0x23bc01e805d8e22 0xf600088bb08be))))) (q (q (q (q (w 0x2b9c254878106f1 0x1ae169804d0206 0x1f433682590439 0x12940e5825701ea) (w 0x10cc46f8a73033e 0xcb469783210b8e 0x104c06780e100d6 0x63425989d10e22)) (q (w 0x74c47782d3007a 0x23cc271845f064e 0x229c6cc812d0706 0x22ec473801f1192) (w 0xf643880210002 0x1eb436f82a906c5 0x36d467a8637137a 0x23242858d99018e))) (q (q (w 0xc580406d803e 0xbc19f80a30426 0x96416f835304ae 0xa5c0ad807d0062) (w 0x3d44a4806d04ee 0x74c1af88ef009a 0x14244a9850b08be 0xe0c47984e3007a)) (q (w 0x23244538d99025a 0x445d88e7003e 0xc619388710042 0xb5c4ea8af300a9) (w 0xcfc60a80a10d92 0x36d409f816f19ea 0x36640e980c701d6 0x138c00088bb08be)))) (q (q (q (w 0x2c2a036c01f1192 0x9640f480330582 0x95c00b82030116 0x147405080a30526) (w 0x15419f4017865a 0x10541be40338426 0x22a412c80350d66 0xe4401783a1079e)) (q (w 0x67c00b82d70066 0x9bc22f8949182a 0xcbc19984e312a6 0xc4196806d04ee) (w 0xe0c479850b0a3a 0x22ec47388a7025a 0x14246cc81d310e2 0xc9c00f88c9007a))) (q (q (w 0x5e010835f0002 0x359420a80a50e1d 0xbe22f82d30396 0x2744017804111bd) (w 0x23cc27188ef0826 0x229c6cc812d0706 0x22ec473801f1192 0xce43880210002)) (q (w 0x15a476684d30741 0x15c35940358406 0x105438984390b52 0x11c40e58d65005e) (w 0xcc4e8803511be 0x1b400b80f51afe 0xc41968333065e 0x117c47782d30a3a))))))) (q (q (q (q (q (q (w 0x14244a9826f0a16 0xe0c47984e3007a 0x7c46488a7025a 0x8400088bb11ce) (w 0x5e6cc832710e2 0x22ec22f805d11dd 0x10340ed40318002 0x80c196803302ee)) (q (w 0x52c07a8d7f009a 0x254c287826f15ee 0x23cc271832703a6 0x229c6cc812d0706) (w 0x22ec473801f1192 0x8401880170a3a 0x52a01ac8710002 0x3d4019403d87de))) (q (q (w 0x384035832d007a 0x274420980c7019e 0x147400b8035031a 0xe0c47984e30062) (w 0x4b445d88e7114e 0x401088ef10e2 0x7c464832703a6 0xc6429940179b32)) (q (w 0xac40fe859d0452 0x56c14b403189ca 0x1d92019c4e3010e 0x3c38085890186) (w 0x25942838a970b7e 0x157c0e480c70066 0x95c01888d50a32 0x237c730845f1292)))) (q (q (q (w 0x138c25d8d0113e6 0x4b41c188f30c92 0x5c47388a71b32 0x25343f8801f1192) (w 0x22ec43882d30042 0x139405440318002 0x44459b822911aa 0x237c01880f51afe)) (q (w 0x19242718d0113e6 0x3664096838311e6 0x239c00f88c9114e 0x21c401080011176) (w 0xe5c5124031802e 0x17c446a85890ab6 0x95c4908013001e 0x25240cc8507030e))) (q (q (w 0x1cc0a1815712a6 0xc402c826f05f6 0xb4c4a687f11cc2 0xeb432484e31a02) (w 0xe0c47989f311be 0x239c4538d99025a 0x7c46488710042 0x3e00088bb002e)) (q (w 0x3c250821912c9 0x23cc3f8864909c6 0x239c4538383129a 0x23246cc812d1176) (w 0x841698001003e 0x392007c01710e2 0x1fc4011818b0a12 0x184c15b8671097e))))) (q (q (q (q (w 0xc0447988df042e 0xd1408988190516 0x3c00f88c903be 0x445d88ef1b32) (w 0x189462188de8027 0x1dfc0298077044a 0x275446a88f313c2 0x17d430a86170e02)) (q (w 0x19c452d8135163a 0x23bc00788a701be 0x5e00088bb08be 0x1eb42d38ad71dad) (w 0x156c2b4823311be 0x860fe804b046e 0x112c01085df11a9 0x36d403c8301065a))) (q (q (w 0x445d81491d46 0x44c00f88c903a6 0x69a010c00f1b32 0x394010826f028a) (w 0x23240e9800f0226 0x864798d99003e 0x8408982bb038d 0x4c44380170fe2)) (q (w 0x3664007801f1192 0x337446a401391de 0x8ec11b81ef03fa 0x36d403c83010896) (w 0x398475187f10292 0x117c00f86130ce2 0x3c009822311be 0x133c00088bb1b32)))) (q (q (q (w 0x3c0898d99001e 0x36d406240139b32 0x184c33887f102ae 0x4c137810d05f6) (w 0x445d8d99001e 0x3e6cc800f099e 0x1fbc3f48c8d0fe5 0x22e408788bc8027)) (q (w 0x23840a788f0802f 0x1400080171822 0x9f445c401f801e 0x22f400b84c70c26) (w 0x5c263801e802f 0x83401f40218002 0x131430b8c930b22 0x7c1cd8a3314ce))) (q (q (w 0xeb422285610612 0x238447588f11112 0x3c00280130042 0x1f0c0d48016803f) (w 0x17d45af40178fc6 0x15840958a791446 0x23c44df83ad088a 0x843e988e11156)) (q (w 0x1400080170026 0x32343e94021801e 0x840d48b250f9e 0x1400080170026) (w 0x184c03f4017801e 0x219400c8a508043 0x1f942b086130042 0x231c46588c1115e)))))) (q (q (q (q (q (w 0x14000801706b2 0x2d544444017801e 0x640d7801e8033 0xe402285cd0026) (w 0x400b812d0056 0x1f0a009c00f000a 0x22e401c840b04be 0x2ada00bcb390002)) (q (w 0x320c2904019897e 0x1e4c1a68336803f 0x68c57a81b30c8e 0x7e3f7800f003e) (w 0x130426281cb1bc5 0x53c22f880513a2 0xb4c22287eb0fbe 0x1f6a010c0050fd2))) (q (q (w 0x7c3d88021174e 0x400b87e30fde 0xcda00bc013001e 0xcb443d87a50c8e) (w 0x321434981a3034a 0x1446080ff15be 0x39bc349401f81a6 0x230400c887b0043)) (q (w 0x1f9400f8865000a 0x4c0008359115e 0x2b8a00cc017001e 0x230443d8d27068e) (w 0x8400f8865000a 0x7c43280051182 0xd6445787e50032 0x5c00780130002)))) (q (q (q (w 0x1f1c015887c8027 0x663018172802f 0x1f3a00fc0390f85 0x22c2010c8850056) (w 0x3c00086030c3e 0x2ce445c40239672 0x7a011c0010046 0x8e00080231672)) (q (w 0x1fa4301809d0fcd 0x3c015831d000a 0xc630f85208057 0x3d450e81dd0f25) (w 0x180c3f38b37072e 0x1fa401887b10936 0x3c00087e3000a 0x1fbc009802b0fba))) (q (q (w 0xef407240138046 0x24e45a940238376 0x194c006402b97a6 0xc60008879001b) (w 0x2c32019c6530719 0x3c00288b3032a 0x119433e40358002 0xe622f82d315ce)) (q (w 0xf60028c170859 0x4334801f001e 0x7dc3bf8224807f 0x106496891513aa) (w 0x2f5c2c985f5187d 0x245c3a286250c42 0xe4c2b0870f0e26 0x272c2608445100a))))) (q (q (q (q (w 0x17d46a6404588be 0x1bac48b89e10c42 0x359401b83d70dda 0xe40208d59008a) (w 0x376c1ef86a70d56 0xe4c1cc84c1098a 0xac22f88051396 0x17342b083ad088a)) (q (w 0x4334801f06b2 0xae01f8195007e 0x48c4b6811d0525 0x243c478403792da) (w 0x364555886f0cfa 0x237401083ad1b3a 0x445c800f000a 0xf4a010c02b118e))) (q (q (w 0x376c1c28065087a 0x23d41d985790982 0x117c376870f0e46 0xf8a01cc6650d02) (w 0x1d3c01c84f30b92 0xb4c0e58d59082a 0x384067866908be 0x1eac73180288073)) (q (w 0x1c8c6b2857901ea 0x1a014c45f0e1e 0x14cc10181fd022e 0x162454b88d30a8e) (w 0x245c56d86250722 0xe4437802912de 0x295447889d1018e 0x2374009816716f2)))) (q (q (q (w 0x117c47188a3000a 0x151400780011172 0x1e01588c70042 0x1c0098031001d) (w 0xcb40ff88688043 0x21fc32980330316 0x3112014c0050302 0x3442e402b81b2)) (q (w 0x4c00380290056 0x62a015c021001e 0xa401580190ca6 0x3c00980070042) (w 0x8c07582648033 0x343de849b01ca 0x3c00980070382 0xb54017400d8032))) (q (q (w 0x1b2c3ae8cf5019e 0x3d423e87170e26 0xe1c24d81d301ca 0x117c2e682d30396) (w 0x219a00cc3ad0ac2 0x39430180f5166e 0x863dd849b03a6 0x646ef877517a5)) (q (w 0x1f1a00cc45f05a6 0x75c3c886030772 0x9bc508402383a6 0x126c072810d022e) (w 0x8c3018c170f8e 0x19a401e80190042 0x4c003800d006a 0xf9c1ea400d801e)))))))) (q (q (q (q (q (w 0x157c1468b588033 0x234c28c839710aa 0x23745bc838b0c06 0x22e406c88a3000a) (w 0x86007800d0002 0x1446e8b371685 0x74c24d80e501ea 0x3445c80210f9e)) (q (w 0x3c0008013000e 0xedc1228048800f 0x9ea006c2ef103e 0x130426289e10de2) (w 0x2a5c24087010e0e 0x5c009c3ad0abe 0x5e22f85cd0302 0x233446783ad0071))) (q (q (w 0x1c2e7800f000a 0x4334801f0b9a 0x374c3568dc08043 0x160c30a85950a4e) (w 0x1b1416086ed0e1e 0xe5c54b84f30b0e 0x180c00b89d10042 0x173400385cf001e)) (q (w 0x19a400f82f308be 0x180c00740178002 0x184c5d388e08043 0x21a401088cd0b0e) (w 0x5c22f80050f92 0x4334801f001e 0x295401088d68047 0x19a400f8023075a)))) (q (q (q (w 0x2e9c43340298002 0x5c1a780290c06 0x29540098669001e 0x1c2e78023075a) (w 0x19a400f845f0b9a 0x27643dd40138002 0x1f1c59b80f5001a 0x7c3de82410042)) (q (w 0x6b43e481410c9e 0x1c000801306b2 0x36334800f000a 0x23fc57e804300e9) (w 0x56c256819918f2 0x2524004843f030e 0x138c3df8da51a02 0x1f4c063840f063a))) (q (q (w 0x193c2e683830392 0x3d400687cb0282 0x7c01087c7166e 0x4c1ac81ad0f92) (w 0x3c00280070002 0x37cc3a0400d8cd2 0x1eec183820b1692 0x1f1c59b80f5001a)) (q (w 0x140d687c90042 0x4c1ac801f08be 0x1c00780010cd2 0x1610b83028003) (w 0x181a003c0010795 0x40e6400d8002 0x432681e0801f 0x5e35e82aa8027))))) (q (q (q (q (w 0x4c2010cbbf0279 0x2ca011c62701fe 0x2ca401040298b7e 0x1b84372869712ee) (w 0x40f64021836a 0xbe00082068057 0x3ba018c00101cd 0x40fa40338002)) (q (w 0xe60008272806b 0xb7201ec00105c1 0x4175403f8002 0x10e00082fe8083) (w 0x20ea022c0010645 0x407440498002 0x14e000829c809b 0xc7a02ac00107e9))) (q (q (w 0x407840578002 0x2e000800a80b3 0xb9a02ec0010a51 0x400a40658002) (w 0x1ae0008536802b 0xdc2036c00105b1 0x402340758002 0x1de0008e0c808f)) (q (w 0x4da012c0010049 0x41f240798002 0x1fe00688ee8003 0x2c82040c00d1191) (w 0x164149408380ce 0x1be03782ae80b3 0x2161cc8c2907a9 0xb0c336805f0265)))) (q (q (q (w 0x2ee42fc8a8d0d6a 0x244c48b869705f2 0x1b7c370820f0422 0xaa41b4868f0dba) (w 0x11202fc1b108de 0xd041fc83c701e6 0x252043c1c107d2 0x28ac1d582890d0a)) (q (w 0x21416480ab1aa2 0x1b8c50f86870eba 0x6c422483690dc2 0x3ec0438c630f5a) (w 0x134c03e84db01ea 0x1ea042c5cf007a 0xf1c5ec804514ee 0x136c1f48341010e))) (q (w 0x11626981c1007a 0x1143d6808500bd 0x173c473847111be 0x62407a8b1480bf) (w 0x1eb40d8805f065a 0x134c03e804518c6 0x17e2e7803d0382 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,125351036977176),(2,12752183471),(3,229),(4,14631420108),(5,1581209),(6,249),(7,16175079617),(8,140202833797313),(9,140202833617041),(10,12281454625),(11,14905473641656705450000),(12,562200970610843167242043049310497915977753),(14,127555161342088),(15,14362001432),(16,6510967951582277932131924004233241),(17,9150157071044766523417),(18,12953559223),(19,5792966772361092284561),(20,140754603090127),(21,11611119749),(23,12617810068),(24,10268876947),(25,10268876933),(26,160531650748420),(27,17114259588),(28,12685000861),(29,14351864157159685283844),(30,14429692051),(31,32038858752763381045100562),(32,118207836004499),(33,972865490711093381),(34,77078171666480789881856145),(35,1044937379943841927),(36,107605171312670936087953412),(37,127554490237064),(38,10537312403),(39,17181450397),(40,9150094023949189095449),(41,17181450385),(42,10537345173),(43,12953559197),(44,86321663197318),(46,1351813),(47,347129224992737911967820327099353746825241),(49,3579028675657600311316),(50,9150431821412455997526),(51,1116978479695929377),(52,9731907719),(53,1417381),(54,12617719941),(55,1085491215791693957),(56,10268778629),(57,10268844169),(58,132506721820808),(59,160531650748437),(60,1148522918877257861),(63,1966192),(64,1835104),(65,9150287705673214468151),(73,1585320401457127453),(88,572010484829003801),(94,72846488364282292471103628),(95,16175128751),(101,4169441595549536411673),(106,871612556682229075378530656281),(113,9150670547927437615113),(118,17594132365324),(123,9150670547927438606481),(131,767606847874518221259964350482),(132,1148544363515281623),(140,1117010915356762244),(144,508962289740161049),(148,14429905031),(156,968374533721956384),(157,983009018435182895615164170244),(174,842259452048605331),(186,118761685901447),(191,1491011),(192,136896043286552),(202,7584145509),(206,17114652855),(234,1153027619761135761),(242,140202833617053),(245,9408879932265995960510),(271,15503646887),(272,15503515783),(278,1720444883556638767),(279,1260133677965090356504646413540273039480127504),(288,16174817457),(289,1751958533056086060),(293,16174686353),(294,132506654728328),(298,55531847393312),(299,12483674284),(321,9445881516148374601911),(327,136905372737751),(329,9798992004),(330,62129185202201),(345,196269603790873),(354,140203236270263),(365,972895724596142177),(374,118209782341785),(377,69825498636343),(404,127008022913177),(413,136354743705713),(414,12953575596),(417,136355549839465),(424,15090972416054921527321),(448,3416084),(458,1603338648727339085),(462,572010484829003831),(474,436893148682518557),(484,968360241816305809),(492,127008022601863),(495,15053020595190753755202),(507,454916890826014737),(512,1085487367500996744),(524,886471457437845056170932953120),(544,16175145191),(549,12819292332),(551,140202229817476),(564,140203907358815),(581,391829112177737745),(603,572010484828733460),(605,9445818456959444689053),(615,136351724019838),(616,311992929939422362203222278210),(617,15101288605),(618,13134550210374361554989),(638,1148550411634614487),(646,195720318345317),(648,136354743591015),(661,127555161325704),(700,193520556580881),(707,8188108882),(726,8523751525),(822,1823994134176776196),(838,3186967),(840,229255154540580),(843,3449113),(846,3547417),(860,33853833920188962826453008),(875,3547447),(876,1878068121400131634),(883,3547457),(888,3481929),(922,1878060425221546052),(924,3481957),(948,1116993323170717828),(955,1441187618107924505),(1008,508962287592349713),(1014,29319919505398866802827289),(1031,4685909895567288541209),(1098,306262368525139988),(1100,306262368525123592),(1104,3837359660480470450184),(1132,7181353014),(1150,188022797295638),(1155,3416421),(1158,3383639),(1163,3416445),(1166,572016532814282784),(1176,3383679),(1197,1441205211435089949),(1207,3416405),(1211,3514721),(1264,3383655),(1272,186922815430681),(1273,140203907670241),(1290,14429904959),(1305,67076719509536),(1306,194068164886560),(1308,118210252169369),(1312,508962289740283936),(1314,4686022487209387999264),(1355,22817841234),(1364,1860040527677186103),(1366,1585329197751148561),(1367,2793594),(1379,208915397484645),(1389,3416132),(1396,436884899660726289),(1397,14611532850162588565536),(1404,869298094457880736),(1405,2924897),(1424,69823350890528),(1428,193520556679200),(1438,3113051),(1444,1612345298226176038),(1474,7674638256168252801159),(1498,572010485298741280),(1502,136353871831094),(1508,62870636594536924620849285),(1514,208915733028965),(1516,136353871487108),(1519,120411020517526),(1531,436900846740176916),(1537,140203907539137),(1539,1116971878934913049),(1549,122408425186410819356295234),(1552,17114521783),(1592,4501491996077509025817),(1600,9150557926050648621188),(1605,15101255833),(1608,3579091736498884837398),(1639,186923754954777),(1654,436899197472735254),(1669,136355548799063),(1703,572017632325910560),(1729,14093884491596093464663),(1731,1603338648727339044),(1785,27985223762),(1892,136349912072213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720983 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xa4a008c011110d 0x56c200407b8062 0x49404b80690332 0x1a343524069837a) (w 0x118c1318077020e 0x11cc39a86910bfe 0x1de1cb896f08d6 0x1da03ec6a90091)) (q (w 0x1de39687230dae 0x52404b802d00f5 0x70c03980b5016e 0x15e421a87ad0496) (w 0x45446a80770a02 0x9a016c0070fa2 0x1fc43d6803d00aa 0x45401681af036e))) (q (q (w 0x9e3e88871066a 0x13ec39185f71be5 0x9c477402d948a 0x6dc1e487ac804f) (w 0x1f4402a8b2100ef 0x6bc51a8578810b 0x52402e807a810f 0x1cc1ec81c30a56)) (q (w 0x45404387ad0496 0x157c46f80850fe2 0xcd447780270ab6 0x1c3e888d510e2) (w 0x1c46488d50b5a 0x1de02a8076804f 0x1cd4336852300f9 0x33402d89070d22)))) (q (q (q (w 0xfdc450872301ba 0xe5c0d784470af2 0xa4c21a8b8480b7 0x31c018803300c6) (w 0x92c03981c30292 0x18e07b87ac8067 0x6d419a802106c9 0x239c0bf802d0992)) (q (w 0x23544388335036a 0x352010c8c9000e 0x1b944b7869712ee 0x9a016c6df0dc2) (w 0x95a010c8870042 0x104017831300d6 0x9e03682930062 0xc14149802b0895))) (q (q (w 0xc60948127007a 0x6543d6803311dd 0xe5c2af87f100b6 0xca401388df0072) (w 0x235445388870252 0x1f441768a390236 0x29c00b4041800e 0xfec1b3822d1836)) (q (w 0x3b451986df0f0e 0x237c0ca86130702 0xc1c225821f04b2 0x28544078127060a) (w 0x4b401887f11d92 0x235446480150082 0xbbc46c8887114e 0x5e45d80070042))))) (q (q (q (q (w 0x15c0df833d06ed 0xc602680588043 0x1794004808f0179 0x11c5ec817517be) (w 0x924035802b0526 0x84027803d0946 0x86120800b00ae 0xae1ca8afb1651)) (q (w 0x843f88aaf199d 0x184c00587d111de 0x2ab2010c00711aa 0x2b1c3d6877f12ee) (w 0x842e7865700a6 0x2c3e888d50c4e 0x22ec00388c90c26 0x235200bc00d002e))) (q (q (w 0xe744434021800e 0xfc36c4041802e 0x2ec39185b10b2e 0x353c48e8bb51922) (w 0x146422f84b709f6 0x23544738613098e 0x1c4438871002a 0x174038804a807f)) (q (w 0x87c22083070ed2 0x1f44438803f11be 0xfe020801711de 0x5c01f80b1110d) (w 0x2c3e8403f801a 0x3b240d48bf68083 0x90457c40478fe2 0x21c40238057037e)))) (q (q (q (w 0x131c020802311de 0x3401f800b002e 0x21c400a891c8047 0xbcc010858b110e) (w 0x340118017098e 0x1f446c18180807f 0x45ea87751262 0x6003800b06be)) (q (w 0x1fc448e81d5180d 0x842c58c7110e2 0x131c313865705e6 0xfc00086130b9e) (w 0x20400680170046 0x1c00688d48003 0x5e64580008017 0x5c3e7828f0fa1))) (q (q (w 0x200bc001003e 0x1a4149400f801e 0x7e01e84dd00de 0x7c3d681b11641) (w 0x5c09680830002 0x5c0078886802f 0x5e1cb8898801f 0x3e000828f001d)) (q (w 0x5e0968ec9002d 0x2ef444380150271 0x4007828f10e2 0x400688ba8003) (w 0x161c005400180fe 0x6000861308be 0x2005c041110d 0x600680070676)))))) (q (q (q (q (q (w 0x3e12186a50069 0x52421a8bc90231 0x1dc02a81cf0a02 0x1fc408a8032802b) (w 0x1eb41258073002a 0x23bc56d87230af2 0x1f440108195072e 0x322c46440159176)) (q (w 0x1f4445d8015003f 0x8e1978364802b 0x38c450844700c5 0x128c1cb8109007a) (w 0x23cc096853511de 0x13d4010855f1176 0x32c0008015036a 0xce00a887111ce))) (q (q (w 0x2cf4049841909a1 0x1b944f0891712ee 0xd600086dd0dbe 0x16c15984d50d71) (w 0x256c3bb80230666 0xcc3f88051006a 0x14640bf81b50056 0x157c43888e7002a)) (q (w 0xa4004402b8042 0x192426d84d30976 0x22ec438805f11de 0x23cc0bf80150a6a) (w 0x26000802b1192 0x2254024803b0d49 0x5c76482b300c2 0xe5c00487f100ce)))) (q (q (q (w 0x5409688710abe 0x26010851902fe 0x83c00d8597001d 0x2d241ea8d870a1a) (w 0x278455486f10e72 0xe5c23587010e0e 0x14642af83ad08be 0x21c447380090042)) (q (w 0x161ab80048013 0x3e0188039005d 0x244798c211175 0x426740158002) (w 0x23ca00bc0090fa2 0x6e0008009006e 0x157c1d683970031 0x27c438087070de2))) (q (q (w 0xc02e800f0fe2 0x1400a80170036 0x229c46a88f30a32 0x1c000800905de) (w 0x2fc0ae82568007 0xbc08c829300d6 0x15445d806500da 0x15e43d640058fa2)) (q (w 0x2b6c126872300e6 0x23541cb80050072 0x22ec27e88c90fa2 0x400188df11e6) (w 0xc3c0134005800e 0x7412b81eb0442 0x1cc125824d00ea 0x15e427d87ad097e))))) (q (q (q (q (w 0x6bc1cb8adb0e46 0x13f446480050fe2 0x237c46a835f0882 0x1f4445d88f30006) (w 0x2902002c0070002 0x23bc22288d500ee 0x1c3e888bb000a 0x6bc02d822e8013)) (q (w 0x11141cb80090fe2 0xd0c47788d502fe 0x1f4400f8007000a 0x4ec57540059176) (w 0xa84373869d122e 0x344064872d0e46 0x111c5748579076a 0xccc35c4009836a))) (q (q (w 0x3e4ad802306d6 0x113c0f58079091d 0x4b41af84a309de 0xc46f84fd000a) (w 0x5600088f31176 0x3b41b5825d001d 0x1fc4764802d0012 0x13f446481b5002a)) (q (w 0x2354473817f0b9e 0x23cc00188df10e2 0x4002812d1176 0x48446a4009800e) (w 0x1c00488ef000a 0x1f8402287ac801f 0x23cc46a800f1192 0x2447780051176)))) (q (q (q (w 0x1fc2007c001000e 0x24477800f052a 0x1600388d5000a 0x1cc0e180431901) (w 0x25bc39185790f5a 0x1f4446a849d152e 0x1422f84f508ea 0xd441ef4009800e)) (q (w 0x13140da8255152e 0x3fc0da8ced0fda 0x21c4002800908be 0x1c0bf88e711aa) (w 0xc4f988de8013 0x400488c911e6 0x2468580048013 0x237a002c00711aa))) (q (q (w 0xc00288f3033a 0x23ca001c00d0002 0x221c60180018002 0xb6c47740058006) (w 0x4b446a84a3000a 0x1c001800b1192 0x243423488fc800b 0x221c46a8a970e02)) (q (w 0x1c000845f0006 0x1445d80ff1a16 0x21c4001800b11aa 0x40088005800e) (w 0x3fc24540098006 0x1eb443880091176 0x7943f8800b0026 0xc0008005110e))))))) (q (w 0x263258282800b 0x24477851111bd 0x221c00282c5004a 0x3400380010006) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h30 h36 h42 h44 h46 h58 h59 h62 h64 h79 h92 h100 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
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
  have u106 := (R u42 Z2117 42)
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
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3988,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z924,(R u101 Z1932 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z285,Z4073,Z285,Z285⟩,(R u21 Z1133 21),(R Z2196 u59 59),Z3352⟩,⟨Z528,(R (R Z1388 u89 89) u92 92),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3707⟩,⟨(R u79 Z756 79),(R Z1658 u92 92),(R u37 (R u21 Z2719 21) 37),Z3879⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4012 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z972,(R u101 Z1985 101),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u79 Z344 79),Z4094,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1190,(R (R Z2273 u100 100) u106 106),Z3458⟩,⟨Z554,Z1540,Z2545,Z3758⟩,⟨(R u79 Z776 79),Z1757,(R Z2803 u126 126),Z3905⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4033 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1041 u92 92),(R u36 Z2024 36),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),Z4134,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1223,Z2383,Z3563⟩,⟨Z598,Z1583,(R Z2616 u59 59),Z3786⟩,⟨(R u79 Z807 79),(R Z1814 u100 100),Z2841,Z3927⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4052,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1082 21),(R u57 (R u42 Z2070 42) 57),Z3317⟩,⟨⟨(R u42 Z479 42),Z4153,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1296,(R u79 Z2417 79),Z3616⟩,⟨(R u79 Z657 79),Z1614,(R u36 Z2653 36),Z3831⟩,⟨Z823,(R u101 Z1889 101),Z2893,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,Z934,(R u101 Z1936 101),(R u122 Z3089 122)⟩,⟨⟨Z289,Z4078,Z289,Z289⟩,(R u21 Z1145 21),Z2214,Z3410⟩,⟨(R Z538 u15 15),(R (R Z1393 u89 89) u123 123),Z2473,Z3713⟩,⟨(R u79 Z763 79),(R u37 (R u1 Z1677 1) 37),Z2753,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4018 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,Z988,(R u101 Z1995 101),Z3231⟩,⟨⟨Z370,(R Z4098 u60 60),Z370,Z370⟩,Z1202,(R u37 Z2290 37),Z3495⟩,⟨Z558,(R Z1551 u126 126),Z2560,Z3762⟩,⟨Z790,(R u36 Z1770 36),Z2812,Z3913⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4037,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R u36 Z2030 36),Z3298⟩,⟨⟨Z460,(R Z4138 u60 60),Z460,Z460⟩,Z1227,Z2390,Z3569⟩,⟨(R Z612 u92 92),(R u79 Z1587 79),Z2627,Z3792⟩,⟨(R u79 Z811 79),(R u36 Z1824 36),Z2855,Z3933⟩⟩,⟨⟨⟨Z173,Z4058,Z173,Z173⟩,(R u85 Z1105 85),(R u42 Z2126 42),Z3322⟩,⟨⟨Z491,(R Z4157 u60 60),Z491,Z491⟩,(R (R Z1313 u30 30) u58 58),(R u79 Z2424 79),Z3620⟩,⟨(R (R Z694 u30 30) u46 46),(R (R Z1631 u28 28) u64 64),Z2675,Z3840⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),Z2906,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,Z956,Z1957,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R Z296 u69 69),Z4086,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1166 85),(R (R Z2220 u105 105) u123 123),Z3427⟩,⟨(R u79 Z543 79),(R u85 Z1481 85),Z2484,Z3719⟩,⟨(R u79 Z767 79),Z1712,(R u62 Z2767 62),Z3895⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4024 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1022,(R u101 Z1999 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z401,Z4125,Z401,Z401⟩,Z1215,(R (R Z2325 u105 105) u125 125),Z3517⟩,⟨Z567,Z1557,(R Z2567 u58 58),Z3774⟩,⟨Z794,(R u36 Z1775 36),Z2824,Z3918⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1068 85),Z2047,Z3308⟩,⟨⟨Z470,Z4143,Z470,Z470⟩,Z1232,(R Z2408 u15 15),Z3575⟩,⟨(R Z616 u92 92),Z1592,(R (R Z2642 u113 113) u123 123),Z3820⟩,⟨Z815,(R (R u36 Z1839 36) u44 44),Z2862,(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z181,(R Z4062 u60 60),Z181,Z181⟩,(R u85 Z1109 85),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3328⟩,⟨⟨Z502,Z4164,Z502,Z502⟩,Z1352,(R u79 Z2428 79),Z3656⟩,⟨Z702,Z1646,Z2682,Z3866⟩,⟨Z901,(R u101 Z1901 101),Z2910,(R Z3958 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,Z968,(R u37 Z1961 37),(R u57 Z3117 57)⟩,⟨⟨Z333,Z4090,Z333,Z333⟩,(R u85 Z1170 85),Z2259,Z3436⟩,⟨Z547,Z1529,(R u57 Z2490 57),Z3752⟩,⟨(R u79 Z772 79),(R u42 (R u36 Z1727 36) 42),Z2776,Z3901⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4028 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1037 u92 92),(R u36 Z2017 36),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z406,Z4129,Z406,Z406⟩,Z1219,(R (R Z2378 u106 106) u126 126),Z3545⟩,⟨(R (R Z589 u28 28) u44 44),Z1566,Z2600,Z3780⟩,⟨(R Z799 u15 15),Z1809,Z2837,Z3923⟩⟩,⟨⟨⟨Z141,(R Z4047 u60 60),Z141,Z141⟩,Z1076,Z2057,(R Z3312 u126 126)⟩,⟨⟨(R u42 Z475 42),Z4148,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u57 Z1248 57),Z2413,Z3589⟩,⟨(R u79 Z647 79),(R u79 Z1598 79),(R (R Z2646 u113 113) u123 123),Z3827⟩,⟨Z819,(R (R u36 Z1844 36) u44 44),(R Z2880 u64 64),Z3944⟩⟩,⟨⟨⟨Z258,Z4069,Z258,Z258⟩,Z1128,(R (R Z2191 u44 44) u59 59),Z3337⟩,⟨Z516,(R (R Z1364 u28 28) u59 59),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3665⟩,⟨Z720,(R Z1654 u92 92),(R Z2694 u100 100),Z3875⟩,⟨Z920,(R u37 Z1908 37),(R u57 Z2925 57),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3989,(R u65 Z19 65),(R u65 Z19 65)⟩,Z925,(R u101 Z1933 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z286,Z4074,Z286,Z286⟩,(R u21 Z1140 21),Z2201,Z3372⟩,⟨Z532,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2466,Z3708⟩,⟨(R u79 Z760 79),Z1659,(R u37 (R u21 Z2720 21) 37),Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,Z982,(R u101 Z1986 101),(R u62 (R (R (R Z3183 u30 30) u46 46) u58 58) 62)⟩,⟨⟨(R u79 Z346 79),Z4095,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1191,(R (R Z2275 u100 100) u106 106),Z3471⟩,⟨(R u79 Z555 79),Z1543,Z2548,Z3759⟩,⟨Z777,(R (R Z1759 u100 100) u106 106),(R Z2804 u126 126),Z3908⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4034,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2025,Z3295⟩,⟨⟨(R u65 Z443 65),Z4135,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1224,Z2385,Z3564⟩,⟨Z600,Z1584,(R Z2618 u59 59),Z3787⟩,⟨(R u79 Z808 79),(R u36 Z1819 36),Z2849,Z3930⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4055,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1083 21),(R u57 (R u42 Z2074 42) 57),Z3318⟩,⟨⟨Z480,Z4154,Z480,Z480⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u79 Z2418 79),Z3617⟩,⟨(R u79 Z660 79),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u36 Z2659 36),Z3832⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),Z2894,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3999,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,(R u101 Z1938 101),(R u122 Z3090 122)⟩,⟨⟨Z290,Z4083,Z290,Z290⟩,(R u85 Z1156 85),(R (R Z2217 u105 105) u123 123),Z3412⟩,⟨(R u79 Z539 79),(R u21 Z1458 21),Z2478,Z3715⟩,⟨(R u79 Z764 79),(R u37 (R u1 Z1678 1) 37),(R u62 Z2764 62),Z3884⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4019 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1016,(R u101 Z1996 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z378,Z4101,Z378,Z378⟩,(R Z1205 u20 20),(R u37 Z2291 37),Z3501⟩,⟨Z562,(R Z1552 u126 126),(R Z2562 u58 58),Z3763⟩,⟨Z791,(R u36 Z1771 36),Z2813,Z3914⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4040,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1064 85),Z2031,Z3299⟩,⟨⟨(R u42 Z463 42),Z4140,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1228,Z2394,Z3570⟩,⟨Z613,Z1588,Z2630,Z3800⟩,⟨(R u79 Z812 79),(R u36 Z1825 36),Z2856,Z3934⟩⟩,⟨⟨⟨Z175,Z4059,Z175,Z175⟩,(R u85 Z1106 85),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3323⟩,⟨⟨Z496,Z4160,Z496,Z496⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2425,Z3652⟩,⟨(R (R Z695 u30 30) u46 46),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2677,Z3841⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1895 101),Z2907,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z957 u20 20),Z1958,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R Z298 u69 69),Z4087,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),(R (R Z2222 u105 105) u123 123),Z3432⟩,⟨(R u79 Z544 79),(R u85 Z1487 85),Z2485,Z3721⟩,⟨(R u79 Z769 79),(R u42 (R u36 Z1723 36) 42),(R u62 Z2768 62),Z3896⟩⟩,⟨⟨⟨Z87,(R Z4025 u20 20),Z87,Z87⟩,Z1025,(R u101 Z2000 101),Z3245⟩,⟨⟨Z403,Z4126,Z403,Z403⟩,Z1216,Z2359,Z3521⟩,⟨(R Z586 u28 28),Z1558,(R Z2590 u113 113),Z3775⟩,⟨Z795,Z1782,Z2829,Z3920⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1069 85),Z2051,Z3309⟩,⟨⟨Z471,Z4144,Z471,Z471⟩,(R u57 Z1239 57),Z2409,Z3577⟩,⟨(R Z617 u92 92),(R u79 Z1595 79),(R Z2643 u113 113),Z3823⟩,⟨Z816,(R (R u36 Z1840 36) u44 44),Z2863,Z3939⟩⟩,⟨⟨⟨Z184,Z4064,Z184,Z184⟩,(R u85 Z1110 85),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3331⟩,⟨⟨(R Z510 u106 106),(R Z4166 u60 60),(R Z510 u106 106),(R Z510 u106 106)⟩,Z1353,Z2429,Z3658⟩,⟨Z703,Z1647,Z2686,Z3868⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),Z2911,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4009,(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R u37 Z1969 37),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z334 79),Z4091,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1171 85),Z2268,Z3437⟩,⟨Z548,Z1532,Z2511,Z3753⟩,⟨(R u79 Z773 79),(R u36 Z1728 36),Z2791,Z3902⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4029 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1038,Z2019,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u1 Z408 1),(R Z4130 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1220,(R (R Z2380 u106 106) u126 126),Z3547⟩,⟨(R (R Z590 u28 28) u44 44),Z1571,Z2601,Z3782⟩,⟨(R u79 Z804 79),Z1811,Z2838,Z3924⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4049,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1077 21),(R Z2058 u100 100),(R Z3313 u126 126)⟩,⟨⟨Z476,Z4149,Z476,Z476⟩,(R u57 Z1251 57),Z2414,Z3613⟩,⟨(R u79 Z648 79),(R u79 Z1599 79),Z2647,Z3828⟩,⟨Z820,(R u37 Z1873 37),(R Z2881 u64 64),Z3945⟩⟩,⟨⟨⟨Z262,Z4070,Z262,Z262⟩,Z1129,(R (R Z2193 u44 44) u59 59),Z3339⟩,⟨Z520,(R (R Z1365 u28 28) u59 59),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3668⟩,⟨Z721,(R Z1655 u92 92),(R Z2696 u100 100),Z3876⟩,⟨Z921,(R u37 Z1909 37),(R u57 Z2926 57),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3991,(R u65 Z21 65),(R u65 Z21 65)⟩,Z926,(R u101 Z1934 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z287,Z4075,Z287,Z287⟩,(R u21 Z1142 21),Z2203,Z3385⟩,⟨(R Z533 u15 15),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2467,Z3710⟩,⟨(R u79 Z761 79),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4016,(R u65 Z62 65),(R u65 Z62 65)⟩,Z983,(R u101 Z1987 101),(R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4096,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1196,Z2276,Z3488⟩,⟨(R u79 Z556 79),(R Z1548 u126 126),Z2551,Z3760⟩,⟨Z788,(R (R Z1760 u100 100) u106 106),Z2806,Z3909⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4035,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),(R u36 Z2028 36),Z3296⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4136,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1225,Z2387,Z3566⟩,⟨Z606,(R u79 Z1585 79),(R Z2619 u59 59),Z3789⟩,⟨(R u79 Z809 79),(R u36 Z1821 36),Z2850,Z3931⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4056,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1103 85),(R u57 Z2076 57),Z3319⟩,⟨⟨Z486,Z4155,Z486,Z486⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2420,Z3618⟩,⟨(R Z669 u69 69),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2669 u20 20) u60 60),Z3833⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),Z2896,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4000,(R u65 Z26 65),(R u65 Z26 65)⟩,Z953,(R u101 Z1940 101),(R u122 Z3092 122)⟩,⟨⟨Z291,Z4084,Z291,Z291⟩,(R u85 Z1157 85),(R Z2218 u105 105),Z3422⟩,⟨Z541,(R Z1470 u30 30),Z2482,Z3716⟩,⟨(R u79 Z765 79),(R u101 (R u65 Z1692 65) 101),Z2765,Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4020 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1018,(R u101 Z1997 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z391,Z4102,Z391,Z391⟩,Z1213,(R u101 Z2311 101),Z3505⟩,⟨Z565,Z1553,(R Z2563 u58 58),Z3764⟩,⟨Z792,(R u36 Z1773 36),Z2814,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1065 85),Z2045,Z3300⟩,⟨⟨(R u42 Z466 42),Z4141,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1230,Z2399,Z3572⟩,⟨(R Z614 u92 92),(R u79 Z1589 79),Z2639,Z3816⟩,⟨(R u79 Z813 79),(R u36 Z1830 36),Z2858,Z3935⟩⟩,⟨⟨⟨Z178,Z4060,Z178,Z178⟩,(R u85 Z1107 85),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3325⟩,⟨⟨Z497,Z4161,Z497,Z497⟩,(R (R Z1335 u89 89) u92 92),(R u79 Z2426 79),Z3653⟩,⟨(R (R Z697 u30 30) u46 46),Z1634,Z2678,Z3854⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1896 101),Z2908,Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4004,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z959 u20 20),(R u37 Z1959 37),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4088,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1168 85),Z2255,Z3433⟩,⟨(R u79 Z545 79),(R (R Z1496 u89 89) u125 125),Z2486,Z3722⟩,⟨(R u79 Z770 79),(R u36 Z1724 36),(R u62 Z2770 62),Z3899⟩⟩,⟨⟨⟨Z88,(R Z4026 u20 20),Z88,Z88⟩,Z1034,Z2011,Z3246⟩,⟨⟨Z404,Z4127,Z404,Z404⟩,Z1217,Z2370,Z3524⟩,⟨(R Z587 u44 44),Z1560,Z2594,Z3776⟩,⟨Z796,Z1785,Z2830,Z3921⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4045,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1073 85),Z2052,Z3310⟩,⟨⟨(R u42 Z472 42),(R Z4145 u60 60),(R u42 Z472 42),(R u42 Z472 42)⟩,(R u57 Z1242 57),Z2411,Z3578⟩,⟨Z618,(R u79 Z1596 79),(R (R Z2644 u113 113) u123 123),Z3825⟩,⟨Z817,(R (R u36 Z1842 36) u44 44),Z2871,Z3942⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4065,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1111 85),Z2170,Z3333⟩,⟨Z512,Z1358,Z2435,Z3661⟩,⟨Z718,Z1648,Z2688,Z3873⟩,⟨(R Z904 u20 20),Z1905,(R u57 Z2923 57),(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4010,(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,(R u37 Z1970 37),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u79 Z335 79),Z4092,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1180,(R (R Z2270 u100 100) u106 106),Z3439⟩,⟨(R u79 Z550 79),Z1537,Z2541,Z3756⟩,⟨(R u79 Z774 79),(R u42 Z1729 42),Z2792,Z3903⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4030 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1039 u92 92),(R u36 Z2022 36),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z429,Z4132,Z429,Z429⟩,Z1221,(R (R Z2381 u106 106) u126 126),Z3550⟩,⟨(R (R Z591 u28 28) u44 44),Z1580,Z2604,Z3783⟩,⟨(R u79 Z805 79),(R Z1812 u100 100),Z2839,Z3925⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4050,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1079 21),(R Z2060 u100 100),(R Z3314 u126 126)⟩,⟨⟨(R u42 Z477 42),Z4150,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1256,(R u79 Z2415 79),Z3614⟩,⟨Z650,Z1601,Z2648,Z3829⟩,⟨Z821,(R u37 Z1875 37),(R Z2884 u64 64),Z3946⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4071,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1130 21),(R (R Z2194 u44 44) u59 59),Z3341⟩,⟨Z521,(R (R Z1366 u28 28) u59 59),(R (R Z2459 u46 46) u64 64),Z3670⟩,⟨Z723,Z1656,(R u37 (R u21 Z2710 21) 37),Z3877⟩,⟨Z922,(R u37 Z1911 37),(R u57 Z2927 57),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3997,(R u65 Z22 65),(R u65 Z22 65)⟩,Z929,(R u101 Z1935 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z288,(R Z4076 u60 60),Z288,Z288⟩,(R u21 Z1144 21),Z2205,Z3395⟩,⟨(R Z534 u15 15),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2472,Z3712⟩,⟨(R u79 Z762 79),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4017 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,Z985,(R u101 Z1988 101),Z3211⟩,⟨⟨Z369,(R Z4097 u60 60),Z369,Z369⟩,Z1197,(R u37 Z2287 37),Z3491⟩,⟨(R u79 Z557 79),(R Z1549 u126 126),Z2554,Z3761⟩,⟨Z789,Z1765,Z2811,Z3910⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1061 85),(R u36 Z2029 36),Z3297⟩,⟨⟨Z459,Z4137,Z459,Z459⟩,Z1226,Z2388,Z3568⟩,⟨Z609,Z1586,(R Z2620 u59 59),Z3791⟩,⟨(R u79 Z810 79),(R u36 Z1822 36),Z2852,Z3932⟩⟩,⟨⟨⟨Z172,Z4057,Z172,Z172⟩,(R u85 Z1104 85),(R u57 Z2080 57),Z3321⟩,⟨⟨Z488,(R Z4156 u60 60),Z488,Z488⟩,(R (R Z1312 u28 28) u58 58),(R u79 Z2421 79),Z3619⟩,⟨Z671,(R (R Z1630 u30 30) u64 64),Z2674,Z3835⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1892 101),Z2903,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4001,(R u65 Z27 65),(R u65 Z27 65)⟩,Z954,(R u101 Z1941 101),Z3095⟩,⟨⟨Z293,Z4085,Z293,Z293⟩,(R u85 Z1159 85),(R (R Z2219 u105 105) u123 123),Z3424⟩,⟨Z542,(R u85 Z1475 85),Z2483,Z3718⟩,⟨(R u79 Z766 79),(R u101 (R u65 Z1698 65) 101),Z2766,Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4021 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1021,(R u101 Z1998 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z400,Z4124,Z400,Z400⟩,Z1214,(R u101 Z2317 101),Z3506⟩,⟨Z566,Z1554,(R Z2565 u58 58),Z3769⟩,⟨Z793,(R u36 Z1774 36),Z2823,Z3917⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1066 85),Z2046,Z3307⟩,⟨⟨(R u42 Z469 42),Z4142,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1231,(R Z2406 u15 15),Z3574⟩,⟨(R Z615 u92 92),(R u79 Z1591 79),(R (R Z2641 u113 113) u123 123),Z3817⟩,⟨Z814,(R u36 Z1831 36),Z2859,Z3936⟩⟩,⟨⟨⟨Z179,Z4061,Z179,Z179⟩,(R u85 Z1108 85),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3327⟩,⟨⟨Z499,(R Z4162 u60 60),Z499,Z499⟩,Z1341,(R u79 Z2427 79),Z3654⟩,⟨Z698,Z1641,Z2680,Z3861⟩,⟨Z883,(R u101 Z1898 101),Z2909,Z3957⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,Z967,(R u37 Z1960 37),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u79 Z331 79),Z4089,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1169 85),Z2256,Z3434⟩,⟨Z546,Z1527,Z2487,Z3724⟩,⟨(R u79 Z771 79),(R u42 (R u36 Z1726 36) 42),(R u62 Z2771 62),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4027 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1036 u92 92),(R u36 Z2016 36),Z3247⟩,⟨⟨Z405,Z4128,Z405,Z405⟩,Z1218,(R (R Z2376 u106 106) u126 126),Z3525⟩,⟨(R (R Z588 u28 28) u44 44),Z1562,Z2598,Z3778⟩,⟨Z797,Z1808,Z2832,(R Z3922 u20 20)⟩⟩,⟨⟨⟨Z139,Z4046,Z139,Z139⟩,(R u85 (R Z1075 u69 69) 85),Z2053,(R Z3311 u126 126)⟩,⟨⟨(R u42 Z474 42),Z4147,(R u42 Z474 42),(R u42 Z474 42)⟩,(R u57 Z1245 57),(R u79 Z2412 79),Z3579⟩,⟨(R u79 Z645 79),Z1597,(R Z2645 u123 123),Z3826⟩,⟨Z818,(R (R u36 Z1843 36) u44 44),Z2872,(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z247,Z4066,Z247,Z247⟩,(R u85 Z1112 85),Z2188,Z3335⟩,⟨Z515,(R (R Z1363 u28 28) u59 59),Z2444,Z3663⟩,⟨Z719,(R Z1653 u92 92),Z2691,Z3874⟩,⟨(R Z906 u20 20),(R u37 Z1906 37),(R u57 Z2924 57),(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4011 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,Z971,(R u37 Z1972 37),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u79 Z343 79),Z4093,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1182,(R (R Z2271 u100 100) u106 106),Z3452⟩,⟨(R u79 Z551 79),Z1538,Z2542,Z3757⟩,⟨(R u79 Z775 79),(R u42 Z1732 42),Z2798,Z3904⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4031 u20 20) u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1040 u92 92),(R u36 Z2023 36),(R Z3261 u125 125)⟩,⟨⟨(R u65 Z434 65),Z4133,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1222,Z2382,Z3557⟩,⟨Z595,(R u79 Z1582 79),(R Z2615 u59 59),Z3784⟩,⟨(R u79 Z806 79),(R Z1813 u100 100),Z2840,Z3926⟩⟩,⟨⟨⟨Z152,Z4051,Z152,Z152⟩,(R u21 Z1080 21),(R u57 (R u42 Z2067 42) 57),(R Z3316 u126 126)⟩,⟨⟨(R u42 Z478 42),(R Z4151 u60 60),(R u42 Z478 42),(R u42 Z478 42)⟩,Z1288,Z2416,Z3615⟩,⟨(R u79 Z656 79),Z1606,(R u36 Z2650 36),Z3830⟩,⟨Z822,(R u37 (R Z1888 u5 5) 37),(R Z2885 u64 64),Z3947⟩⟩,⟨⟨⟨Z284,Z4072,Z284,Z284⟩,(R u21 Z1131 21),(R (R Z2195 u44 44) u59 59),Z3351⟩,⟨Z522,(R Z1367 u59 59),(R (R Z2460 u44 44) u64 64),Z3672⟩,⟨(R u79 Z751 79),(R Z1657 u92 92),(R u37 (R u21 Z2716 21) 37),Z3878⟩,⟨Z923,(R Z1931 u46 46),(R u57 Z2928 57),Z3987⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
