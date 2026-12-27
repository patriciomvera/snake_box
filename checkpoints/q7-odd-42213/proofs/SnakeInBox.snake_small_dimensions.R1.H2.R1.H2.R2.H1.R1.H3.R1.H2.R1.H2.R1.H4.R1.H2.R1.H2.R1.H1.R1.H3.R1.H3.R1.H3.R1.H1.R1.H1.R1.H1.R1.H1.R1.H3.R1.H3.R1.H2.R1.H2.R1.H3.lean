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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1335403) (lf 155655) (lf 155655)) (lf 1368103) (lf 6510223439) (lf 140754602934462)) (node (node (lf 112711552966797) (lf 14362894422) (lf 112711552966797) (lf 112711552966797)) (lf 16040452239) (lf 6376087635) (lf 3309867)) (node (lf 47832446984199) (lf 368669) (lf 13134550210374361710628) (lf 3408225)) (node (lf 14966841505) (lf 6912794631) (lf 69826438291535) (lf 123154966773776))) (node (node (node (lf 2483200005) (lf 15436415078) (lf 2483200005) (lf 2483200005)) (lf 97318121824421) (lf 132505178579089) (lf 1157561459784024256)) (node (node (lf 7674638256168252850312) (lf 123159530176596) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833321) (lf 53332690034775) (lf 3473719)) (node (lf 14429642887) (lf 12953575607) (lf 13208364209366475784230) (lf 3424615)) (node (lf 35736342732825) (lf 1477237857751449668) (lf 62129856946257) (lf 116558433779736))) (node (node (node (lf 4765048839) (lf 15772057652) (lf 4765048839) (lf 4765048839)) (lf 1433763) (lf 990910679573102740) (lf 3383707)) (node (node (lf 29139004497941) (lf 125359358771296) (lf 29139004497941) (lf 29139004497941)) (lf 1387137825643986964) (lf 15101321423) (lf 3375433)) (node (lf 119307817394327) (lf 1441187619047604256) (lf 136905372803303) (lf 3359091)) (node (lf 15100813465) (lf 1679437) (lf 1007699) (lf 10469531676))) (node (node (node (lf 1677860873) (lf 139650191573046) (lf 1677860873) (lf 1677860873)) (lf 3288719399) (lf 122060220711062) (lf 3490073)) (node (node (lf 117108525703317) (lf 16644882534) (lf 117108525703317) (lf 117108525703317)) (lf 516155) (lf 141302345490649) (lf 3473749)) (node (lf 14698111123) (lf 5704884293) (lf 62129722662957) (lf 3383707)) (node (lf 417827) (lf 7449731143) (lf 140754200363224) (lf 12215148598)))) (node (node (node (node (lf 1335429) (lf 2031779) (lf 1335429) (lf 1335429)) (lf 10846928735012479320070) (lf 7583965261) (lf 141304358969569)) (node (node (lf 113809185431687) (lf 15302418532) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446959) (lf 122060556427418) (lf 3244337)) (node (lf 100615582834835) (lf 69823350956091) (lf 1892455) (lf 3514795)) (node (lf 12819062927) (lf 127007486173319) (lf 140203907735783) (lf 131951059927056))) (node (node (node (lf 10000343173) (lf 2031784) (lf 10000343173) (lf 10000343173)) (lf 128104984289417) (lf 5839167571) (lf 3227907)) (node (node (lf 82814444134824463330082835) (lf 15772319828) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751733905) (lf 69825498701903) (lf 3309885)) (node (lf 1253401) (lf 17114341567) (lf 130857454854310) (lf 3178861)) (node (lf 53330676293661) (lf 1477237857751433224) (lf 13577312605488242360368) (lf 126454038577176))) (node (node (node (lf 10134610055) (lf 105565330604086) (lf 10134610055) (lf 10134610055)) (lf 401453) (lf 1540282755446358038) (lf 3457297)) (node (node (lf 46732801155093) (lf 131956428636256) (lf 46732801155093) (lf 46732801155093)) (lf 34638307581975) (lf 17114587355) (lf 3490121)) (node (lf 720660063086346376) (lf 140750441922720) (lf 136904835899561) (lf 3252619)) (node (lf 106113677893785) (lf 14027432133) (lf 679987) (lf 123155772080156))) (node (node (node (lf 92919001325703) (lf 117660629778496) (lf 92919001325703) (lf 92919001325703)) (lf 3154436111) (lf 136904298930391) (lf 3293473)) (node (node (lf 99516339626117) (lf 2031723) (lf 99516339626117) (lf 99516339626117)) (lf 12752216218) (lf 9445746397716005191840) (lf 3408215)) (node (lf 1946378261) (lf 6778560517) (lf 7315693613) (lf 3506559)) (node (lf 1351717) (lf 100949364644900102929432590) (lf 8523833403) (lf 1335363)))) (node (node (node (node (lf 1597575) (lf 12215189558) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 7583965201) (lf 141304358772929)) (node (node (lf 13892706439) (lf 1597547) (lf 13892706439) (lf 13892706439)) (lf 106114751783081) (lf 123709890928797) (lf 3391797)) (node (lf 14429659287) (lf 69823216705591) (lf 57731273252903) (lf 3375461)) (node (lf 855771900466610318) (lf 1035941177349128326) (lf 140203907735727) (lf 10200834072))) (node (node (node (lf 11074183301) (lf 12080144436) (lf 11074183301) (lf 11074183301)) (lf 1044928033423917192) (lf 5839151123) (lf 3318163)) (node (node (lf 84672462880915) (lf 123159664394326) (lf 84672462880915) (lf 84672462880915)) (lf 8855234388183685070992) (lf 12913288357932669026382) (lf 3375425)) (node (lf 18143619751945) (lf 12819292335) (lf 130857387475110) (lf 3285391)) (node (lf 53330676293649) (lf 1794253) (lf 141303419347153) (lf 16644243480))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (lf 892973) (lf 122610110881991) (lf 3162391)) (node (node (lf 83417800140907063963435012) (lf 15301697636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1396149973036613654) (lf 17114587343) (lf 3293515)) (node (lf 972865490711117960) (lf 1597507) (lf 909419) (lf 3375485)) (node (lf 123708011454621) (lf 14832738501) (lf 2039989) (lf 15771861020))) (node (node (node (lf 92919001391241) (lf 12885778496) (lf 92919001391241) (lf 92919001391241)) (lf 7449468943) (lf 123709622493337) (lf 3326245)) (node (node (lf 7822230220957683957892) (lf 16644964464) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 483357) (lf 6913040483) (lf 3539287)) (node (lf 121506572230797) (lf 117111747289221) (lf 1080994218401956012) (lf 11275468816)) (node (lf 10773348923200854310916) (lf 14027448463) (lf 69826438225983) (lf 14362632278)))) (node (node (node (node (lf 1089541) (lf 14228455508) (lf 1089541) (lf 1089541)) (lf 127005875298439) (lf 123709085573265) (lf 141303419248833)) (node (node (lf 97316511015053) (lf 2031811) (lf 97316511015053) (lf 97316511015053)) (lf 132504104607919) (lf 1008927827197329564) (lf 3522869)) (node (lf 12282159251) (lf 106115691405495) (lf 13208364209916567371846) (lf 3506533)) (node (lf 999903581619536014) (lf 5436399625) (lf 8855513644349823500462) (lf 100065759117336))) (node (node (node (lf 1543577607) (lf 123157382692916) (lf 1543577607) (lf 1543577607)) (lf 10994736881380318609442) (lf 1531270608053633044) (lf 3449251)) (node (node (lf 46730922074131) (lf 15772336214) (lf 46730922074131) (lf 46730922074131)) (lf 92484965266054652776169490) (lf 123710025162959) (lf 3506497)) (node (lf 1261021641035644936) (lf 9371810785588751548590) (lf 7584161895) (lf 3441009)) (node (lf 12953329821) (lf 1925327) (lf 9445818464107209818288) (lf 11275567132))) (node (node (node (lf 1140924423) (lf 12214689846) (lf 1140924423) (lf 1140924423)) (lf 15906218149) (lf 122060287959238) (lf 3375385)) (node (node (lf 99516339626131) (lf 139653278580836) (lf 99516339626131) (lf 99516339626131)) (lf 12752183446) (lf 193520556818512) (lf 3178833)) (node (lf 12550643867) (lf 811075) (lf 1958123) (lf 3473789)) (node (lf 123708011454609) (lf 1695823) (lf 17249018089) (lf 1376291))) (node (node (node (lf 95118293082253) (lf 139650862661696) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 1008925627905638552) (lf 3162411)) (node (lf 30238247673863) (lf 532525) (lf 59930162520101) (lf 3490139)) (node (lf 990879889489084556) (lf 5839118407) (lf 62129856897103) (lf 9664225296)) (node (lf 125906229469349) (lf 16040845519) (lf 1720444884026638398) (lf 15302156388))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044899) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239724199943) (lf 7583965263) (lf 1153061708313116862)) (node (node (lf 918828891648401540) (lf 15033172035) (lf 918828891648401540) (lf 918828891648401540)) (lf 8781505959783715618958) (lf 12765696389844703002650) (lf 3326251)) (node (lf 10256632912558071889926) (lf 11658630516849915559964) (lf 13134568224772871192612) (lf 3440993)) (node (lf 10403111055) (lf 56630687948871) (lf 69826438291503) (lf 125353990062096))) (node (node (node (lf 4630683653) (lf 1376363) (lf 4630683653) (lf 4630683653)) (lf 97318121824393) (lf 132506252353681) (lf 3162371)) (node (node (lf 7674638256168252833928) (lf 125358553464916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 69825498701915) (lf 3506487)) (node (lf 14429905047) (lf 140200686117047) (lf 128108608413863) (lf 3457383)) (node (lf 53328528777241) (lf 1477224662940811272) (lf 13577312605488510992464) (lf 117657945423896))) (node (node (node (lf 10134560903) (lf 131953475846196) (lf 10134560903) (lf 10134560903)) (lf 1532067) (lf 1761367) (lf 3178761)) (node (node (lf 46731190542357) (lf 126458870415456) (lf 46731190542357) (lf 46731190542357)) (lf 12148048020) (lf 17114603743) (lf 3408201)) (node (lf 119307280507017) (lf 141300197744817) (lf 132506789404841) (lf 3391859)) (node (lf 12953329809) (lf 7315529805) (lf 1007667) (lf 13087506460))) (node (node (node (lf 9739988966106397196292) (lf 12885450816) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228259887) (lf 123709622509781) (lf 3522841)) (node (node (lf 99516071190661) (lf 139653412798566) (lf 99516071190661) (lf 99516071190661)) (lf 4228341811) (lf 141302345474265) (lf 3490133)) (node (lf 14698373275) (lf 6778626117) (lf 7584194637) (lf 3408255)) (node (lf 811043) (lf 5302181903) (lf 1040507) (lf 12885426211)))) (node (node (node (node (lf 1597573) (lf 17046683683) (lf 1597573) (lf 1597573)) (lf 10847144907794593103878) (lf 62128917192781) (lf 141304358969537)) (node (node (lf 11745239183) (lf 15435874371) (lf 11745239183) (lf 11745239183)) (lf 62126769446957) (lf 123709890978005) (lf 3309873)) (node (lf 118207768879251) (lf 35738356211759) (lf 57731273482279) (lf 3539297)) (node (lf 14966841499) (lf 127008023044231) (lf 132507192058063) (lf 16644177936))) (node (node (node (lf 11074084997) (lf 17047027838) (lf 11074084997) (lf 11074084997)) (lf 792726454291169416) (lf 6107603027) (lf 3252619)) (node (node (lf 10134659219) (lf 131955623329876) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 69825364451415) (lf 3211583)) (node (lf 18143619768341) (lf 12819325111) (lf 1071984270166769830) (lf 3309933)) (node (lf 35736342700049) (lf 12175328519692063703106) (lf 13577312604388730732592) (lf 10201423896))) (node (node (node (lf 11208351879) (lf 12214362166) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 1540278906820018198) (lf 3522835)) (node (node (lf 46731190509573) (lf 16644833376) (lf 46731190509573) (lf 46731190509573)) (lf 1396149973036711974) (lf 140202699579599) (lf 3162443)) (node (lf 972865490711134356) (lf 1153027620231053472) (lf 136905372803241) (lf 3449251)) (node (lf 123705863938201) (lf 14832771277) (lf 1666398938913718322) (lf 125354795368476))) (node (node (node (lf 84122371432581) (lf 123158187999296) (lf 84122371432581) (lf 84122371432581)) (lf 7449468967) (lf 123709622509721) (lf 3178789)) (node (node (lf 117108525670533) (lf 2031851) (lf 117108525670533) (lf 117108525670533)) (lf 4362559517) (lf 9445746397716005126304) (lf 3424599)) (node (lf 2214830101) (lf 55531042086981) (lf 110016382146554406048989228) (lf 3539327)) (node (lf 55528894341157) (lf 14027448519) (lf 1007725) (lf 14227767331)))) (node (node (node (node (lf 1335443) (lf 12886278208) (lf 1335443) (lf 1335443)) (lf 100616656707719) (lf 62128917192721) (lf 141303956250849)) (node (node (lf 927837190414786694) (lf 16107044931) (lf 927837190414786694) (lf 927837190414786694)) (lf 97318524493969) (lf 123709890863261) (lf 3424565)) (node (lf 100615582834823) (lf 69823216672815) (lf 61029808365639) (lf 3391845)) (node (lf 999887088542466190) (lf 5436399685) (lf 140203773452495) (lf 10939990040))) (node (node (node (lf 13221666949) (lf 13087703092) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957384) (lf 1744981) (lf 3326211)) (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 123710025195735) (lf 3408193)) (node (lf 10330320810210796666888) (lf 140200551833775) (lf 1908841) (lf 3342703)) (node (lf 10625756967207516209168) (lf 1925325) (lf 9445818464107210014928) (lf 139648178307096))) (node (node (node (lf 13356032135) (lf 123157516910646) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 122610110881943) (lf 3211543)) (node (node (lf 86321931657363) (lf 15772450916) (lf 86321931657363) (lf 86321931657363)) (lf 11437260579116744491030) (lf 9371954918371161194702) (lf 3342667)) (node (lf 1269787) (lf 565315) (lf 876643) (lf 3391869)) (node (lf 106113677861009) (lf 13758931085) (lf 1876181) (lf 131951865233436))) (node (node (node (lf 9887652997286160605188) (lf 15772155968) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 91277957943850287122137102) (lf 136903762026649) (lf 3211559)) (node (node (lf 1237015) (lf 139654083887216) (lf 1237015) (lf 1237015)) (lf 4362510365) (lf 106993846205060452603936802) (lf 3359067)) (node (lf 720662262378037388) (lf 954875284410613892) (lf 1067481769849749676) (lf 98965710602256)) (node (lf 99517413531813) (lf 14966972615) (lf 1720444884832075870) (lf 15033172003)))) (node (node (node (node (lf 1409359877) (lf 14362673238) (lf 1409359877) (lf 1409359877)) (lf 6715398561535624495238) (lf 132505178595473) (lf 1157564758855909600)) (node (node (lf 6493974569610265067656) (lf 17046683715) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849681) (lf 995415378645057692) (lf 3359031)) (node (lf 14429642899) (lf 12953575611) (lf 13208364209916567371814) (lf 3539301)) (node (lf 999903581216882830) (lf 5436383241) (lf 9372026984762365821102) (lf 105563317338136))) (node (node (node (lf 4764803079) (lf 125356405981236) (lf 4764803079) (lf 4764803079)) (lf 1433773) (lf 1531270608053633044) (lf 3482023)) (node (node (lf 46731190509587) (lf 131955757547606) (lf 46731190509587) (lf 46731190509587)) (lf 1482805) (lf 140202833862871) (lf 3522881)) (node (lf 1261025489527685128) (lf 1581121) (lf 7584161893) (lf 3457393)) (node (lf 15100813469) (lf 1794243) (lf 9445818464106941382832) (lf 98966515908636))) (node (node (node (lf 1677795335) (lf 15772074038) (lf 1677795335) (lf 1677795335)) (lf 15906218125) (lf 999917878962077846) (lf 3408153)) (node (node (lf 117108525670547) (lf 15435915366) (lf 117108525670547) (lf 117108525670547)) (lf 12282282134) (lf 193520556818464) (lf 3375445)) (node (lf 14698127515) (lf 1614019) (lf 1941613) (lf 3506557)) (node (lf 1335331) (lf 6376005711) (lf 17249018073) (lf 1376419))) (node (node (node (lf 112710479126669) (lf 14227767363) (lf 112710479126669) (lf 112710479126669)) (lf 11745419407) (lf 1117012018962530456) (lf 3195179)) (node (lf 47830433718279) (lf 532509) (lf 59930430971941) (lf 3211615)) (node (lf 990879889489035404) (lf 6912860231) (lf 62129856897071) (lf 13087408144)) (node (lf 125905424130181) (lf 16040714383) (lf 141304358887615) (lf 15435874339))))) (node (node (node (node (node (lf 1106053) (lf 16107462768) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 62128917192783) (lf 140203706269886)) (node (node (lf 1216014783430647814) (lf 15033983072) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1450033) (lf 14832853147) (lf 3457327)) (node (lf 10256777027746147745798) (lf 1564735) (lf 13134568226422339960868) (lf 3473761)) (node (lf 12819062935) (lf 127008023109831) (lf 110620845065368920025317422) (lf 126453501706256))) (node (node (node (lf 4630814725) (lf 1925288) (lf 4630814725) (lf 4630814725)) (lf 128104447402121) (lf 1080987069898670284) (lf 3187075)) (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 53332690001999) (lf 3522871)) (node (lf 118209782145159) (lf 12953575599) (lf 131407143297191) (lf 3506535)) (node (lf 35736342732817) (lf 1477237857080344584) (lf 13577312605488510992432) (lf 123155503644696))) (node (node (node (lf 11208302727) (lf 16644472884) (lf 11208302727) (lf 11208302727)) (lf 1053944579064430754) (lf 52232641372183) (lf 3293453)) (node (node (lf 29138736029701) (lf 15033262176) (lf 29138736029701) (lf 29138736029701)) (lf 1499191) (lf 140202699612375) (lf 3424585)) (node (lf 119307280490633) (lf 106115624206496) (lf 136904835915945) (lf 3506547)) (node (lf 15101075617) (lf 7315497029) (lf 811091) (lf 116558702215196))) (node (node (node (lf 84122371432583) (lf 13087801408) (lf 84122371432583) (lf 84122371432583)) (lf 7449485359) (lf 136903762043093) (lf 3195163)) (node (node (lf 117108257235077) (lf 16107044971) (lf 117108257235077) (lf 117108257235077)) (lf 4228341787) (lf 9445746397716005191888) (lf 3539285)) (node (lf 981886983818403986) (lf 6778691653) (lf 7584194605) (lf 3441023)) (node (lf 1351843) (lf 7449862223) (lf 1007707) (lf 12886237248)))) (node (node (node (node (lf 1204359) (lf 17046986878) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 7584096337) (lf 141304358904033)) (node (node (lf 13892722831) (lf 15436636262) (lf 13892722831) (lf 13892722831)) (lf 62126769446929) (lf 123709890977949) (lf 3227955)) (node (lf 10268893319) (lf 69823350956087) (lf 61029942616135) (lf 3228003)) (node (lf 12819030159) (lf 1035945575865442498) (lf 132507192058031) (lf 139647641436176))) (node (node (node (lf 10000375941) (lf 100067638165556) (lf 10000375941) (lf 10000375941)) (lf 1044931881915957412) (lf 5704933395) (lf 3260675)) (node (node (lf 10403094675) (lf 16644735060) (lf 10403094675) (lf 10403094675)) (lf 132503030800529) (lf 69825364418639) (lf 3277119)) (node (lf 13745439023113) (lf 140200551866551) (lf 127558852591782) (lf 3342701)) (node (lf 53328528744465) (lf 1695949) (lf 141303419363505) (lf 15771828248))) (node (node (node (lf 13355835527) (lf 13087719478) (lf 13355835527) (lf 13355835527)) (lf 368677) (lf 1540282755446259734) (lf 3178773)) (node (node (lf 46732801187861) (lf 139653010145376) (lf 46732801187861) (lf 46732801187861)) (lf 1396149973036711958) (lf 14967038159) (lf 3195211)) (node (lf 972861642219094152) (lf 1153027620231053472) (lf 1080992019110461608) (lf 3187075)) (node (lf 106113677893777) (lf 15906513101) (lf 2040037) (lf 126454307012636))) (node (node (node (lf 92918464454789) (lf 125357211287616) (lf 92918464454789) (lf 92918464454789)) (lf 4228243471) (lf 136903762043033) (lf 3227941)) (node (node (lf 117110136348821) (lf 17046683755) (lf 117110136348821) (lf 117110136348821)) (lf 532539) (lf 9445746397715736690848) (lf 3473751)) (node (lf 88521223397525) (lf 55531042021381) (lf 132507057823917) (lf 85771570872336)) (node (lf 55528894275589) (lf 14966989007) (lf 25502367852) (lf 14228414548)))) (node (node (node (node (lf 1597587) (lf 1376323) (lf 1597587) (lf 1597587)) (lf 127005875314855) (lf 101553901350691461298487312) (lf 141303956250817)) (node (node (lf 1187857) (lf 16107724912) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 121510330736797) (lf 3473717)) (node (lf 118207768879239) (lf 11732417495893935570990) (lf 61029808365607) (lf 3424613)) (node (lf 999903581619568790) (lf 4765294601) (lf 140203773452463) (lf 11275534360))) (node (node (node (lf 7231862348606289805445) (lf 116560312827956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044931881915941000) (lf 186922681647172) (lf 3350935)) (node (node (lf 15944596496403) (lf 126458199326806) (lf 15944596496403) (lf 15944596496403)) (lf 3959873587) (lf 140202833862875) (lf 3440961)) (node (lf 10330320810210796666888) (lf 17114325175) (lf 62129454243941) (lf 3375473)) (node (lf 10805813401) (lf 1695939) (lf 9445818464107210014896) (lf 10469269532))) (node (node (node (lf 7305658333200028598407) (lf 125356540198966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 119311441649815) (lf 3277079)) (node (node (lf 99516071190675) (lf 131956697071716) (lf 99516071190675) (lf 99516071190675)) (lf 104465886920854) (lf 1843297) (lf 3457357)) (node (lf 1270046982634954770) (lf 581699) (lf 1007723) (lf 3416479)) (node (lf 123705863905425) (lf 14832738445) (lf 1876149) (lf 16644276252))) (node (node (node (lf 86321394720901) (lf 131954281152576) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 136904298930329) (lf 3227943)) (node (node (lf 30238247673875) (lf 17047683198) (lf 30238247673875) (lf 30238247673875)) (lf 532533) (lf 1876069) (lf 3391835)) (node (lf 8117288054694580748428) (lf 1026932878448541828) (lf 1957999) (lf 100065222246416)) (node (lf 125905692598437) (lf 16040714439) (lf 1720444884832075838) (lf 15033720928)))) (node (node (node (node (lf 2483101701) (lf 15033761888) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 132506252353741) (lf 1157564758855909568)) (node (node (lf 7674566190327676371080) (lf 17047249022) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766697) (lf 1008927826794610844) (lf 3408183)) (node (lf 118209782145171) (lf 140200686117051) (lf 13208337187768711561254) (lf 3359079)) (node (lf 1318945) (lf 7046995977) (lf 9372022478413690945710) (lf 10201096216))) (node (node (node (lf 2617434119) (lf 126455917625396) (lf 2617434119) (lf 2617434119)) (lf 1417379) (lf 186922681532436) (lf 3514795)) (node (node (lf 46732801122323) (lf 16644751446) (lf 46732801122323) (lf 46732801122323)) (lf 3557187605) (lf 15101321431) (lf 3547567)) (node (lf 1261025489527668744) (lf 4362592305) (lf 136904835916005) (lf 3482023)) (node (lf 10805780625) (lf 1925339) (lf 9445818463007429755056) (lf 100066027552796))) (node (node (node (lf 13745036271621) (lf 131953610063926) (lf 13745036271621) (lf 13745036271621)) (lf 1062946280693858444) (lf 122060287959190) (lf 3424537)) (node (node (lf 86321931657349) (lf 15772467302) (lf 86321931657349) (lf 86321931657349)) (lf 104465886920854) (lf 1585320401457250336) (lf 3391829)) (node (lf 102814874558611) (lf 1630403) (lf 7584194661) (lf 3539325)) (node (lf 303139) (lf 7449747535) (lf 16712016089) (lf 12080021539))) (node (node (node (lf 95118293049477) (lf 14228676692) (lf 95118293049477) (lf 95118293049477)) (lf 16040452263) (lf 1117015867454570648) (lf 3244331)) (node (lf 47832447000599) (lf 434221) (lf 13134568226422340206660) (lf 3318163)) (node (lf 10805797015) (lf 6912925767) (lf 69826572574799) (lf 116557896908816)) (node (lf 99517413499013) (lf 8781650092566125265038) (lf 140754603065566) (lf 15436374118))))) (node (node (node (node (node (lf 1204357) (lf 2031651) (lf 1204357) (lf 1204357)) (lf 56628540137479) (lf 6510223437) (lf 141304358969585)) (node (node (lf 9731956871) (lf 15301640259) (lf 9731956871) (lf 9731956871)) (lf 35737416622097) (lf 14967070875) (lf 3211569)) (node (lf 10268893331) (lf 35738356244535) (lf 1062977070777794724) (lf 3490145)) (node (lf 14966546583) (lf 118211393151111) (lf 110621361578709332567638062) (lf 15771762704))) (node (node (node (lf 9463472261) (lf 16107503728) (lf 9463472261) (lf 9463472261)) (lf 128104447385737) (lf 1080978823360118928) (lf 3195139)) (node (node (lf 1812111379) (lf 14227955796) (lf 1812111379) (lf 1812111379)) (lf 132503030833297) (lf 69825498701911) (lf 3178813)) (node (lf 7896026202252887867526) (lf 140200686117039) (lf 130857454854342) (lf 3539303)) (node (lf 53328528777233) (lf 1477237857751449608) (lf 13577312605488510795824) (lf 125354526933016))) (node (node (node (lf 13355786375) (lf 139650057355316) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 1540282755446358086) (lf 3244303)) (node (node (lf 46730922074117) (lf 15772418144) (lf 46730922074117) (lf 46730922074117)) (lf 34638307680279) (lf 14967070935) (lf 3457353)) (node (lf 119307817394313) (lf 140750441922736) (lf 132506789388457) (lf 3539315)) (node (lf 88521223381137) (lf 12249124497688531337228) (lf 811059) (lf 117658213859356))) (node (node (node (lf 92918464454791) (lf 116561118134336) (lf 92918464454791) (lf 92918464454791)) (lf 4228243495) (lf 119311441764505) (lf 3293467)) (node (node (lf 117110136316053) (lf 16108052592) (lf 117110136316053) (lf 117110136316053)) (lf 12819325083) (lf 8302034753247350751392) (lf 3359063)) (node (lf 1286173) (lf 5704818693) (lf 7315693645) (lf 3473791)) (node (lf 1368227) (lf 7449731087) (lf 8523833435) (lf 1597475)))) (node (node (node (node (lf 1335431) (lf 12080971828) (lf 1335431) (lf 1335431)) (lf 96218610196615) (lf 6510223377) (lf 141304358904001)) (node (node (lf 11745222791) (lf 1925187) (lf 11745222791) (lf 11745222791)) (lf 11215908654132681342992) (lf 121510733455517) (lf 3375413)) (node (lf 12282175639) (lf 69823350956079) (lf 61029942616103) (lf 3342691)) (node (lf 14966841487) (lf 963883583311200390) (lf 140203907735759) (lf 85772107743256))) (node (node (node (lf 13221601413) (lf 105565196386356) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 6107619411) (lf 3293443)) (node (node (lf 10403111059) (lf 139652204838996) (lf 10403111059) (lf 10403111059)) (lf 132504104607889) (lf 12913153249393756520526) (lf 3350935)) (node (lf 18143619768329) (lf 17114325179) (lf 1071984270166769830) (lf 3211631)) (node (lf 53330676293657) (lf 1679555) (lf 141303419347177) (lf 131951596797976))) (node (node (node (lf 11208417415) (lf 116560447045686) (lf 11208417415) (lf 11208417415)) (lf 7315234853) (lf 12617996332616565440534) (lf 3227925)) (node (node (lf 46732801122309) (lf 126459138850916) (lf 46732801122309) (lf 46732801122309)) (lf 1396146124410372118) (lf 17114587351) (lf 3244363)) (node (lf 972865490711134344) (lf 140750441808032) (lf 893035) (lf 3219847)) (node (lf 123705863938193) (lf 14027432077) (lf 2040021) (lf 10469859356))) (node (node (node (lf 92919001325701) (lf 126456722931776) (lf 92919001325701) (lf 92919001325701)) (lf 7449600047) (lf 136904298930389) (lf 3309861)) (node (node (lf 7822230218758660702340) (lf 17047576702) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 483381) (lf 9445746396616225063072) (lf 3490135)) (node (lf 86322065875085) (lf 97926681115943859833552900) (lf 132507057627309) (lf 10939924496)) (node (lf 10773132750418740527108) (lf 16040730831) (lf 2089087) (lf 14362001443)))) (node (node (node (node (lf 873787397950718084) (lf 1597608) (lf 873787397950718084) (lf 873787397950718084)) (lf 127004935774343) (lf 132506252353743) (lf 141303956119745)) (node (node (lf 82209907429036952849072136) (lf 2031683) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751783057) (lf 1008927827197329612) (lf 3506485)) (node (lf 118209782161559) (lf 11732696719620923932718) (lf 61029808136231) (lf 3457381)) (node (lf 999903581619568782) (lf 7047094343) (lf 131407143362735) (lf 98966247473176))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 483375) (lf 186922681647124) (lf 3416479)) (node (node (lf 29138736029715) (lf 14362173526) (lf 29138736029715) (lf 29138736029715)) (lf 3691405331) (lf 15101321435) (lf 3473729)) (node (lf 1261025489527685140) (lf 17114325167) (lf 7047274597) (lf 3408241)) (node (lf 10805813393) (lf 1794255) (lf 8892402629997261095088) (lf 10940022812))) (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 122609976533143) (lf 3293463)) (node (node (lf 117108257235091) (lf 16644866148) (lf 117108257235091) (lf 117108257235091)) (lf 12752183462) (lf 53332689952801) (lf 3359055)) (node (lf 10537361555) (lf 680003) (lf 1941739) (lf 3441021)) (node (lf 123708011454617) (lf 15906480269) (lf 1745077) (lf 139648446742556))) (node (node (node (lf 95117487743109) (lf 16644571200) (lf 95117487743109) (lf 95117487743109)) (lf 16040468655) (lf 1117015867454570708) (lf 3309863)) (node (lf 47830433718291) (lf 4362444829) (lf 59930162520133) (lf 3440987)) (node (lf 990879889489084564) (lf 1630279) (lf 69826572574823) (lf 105562780467216)) (node (lf 99517145063557) (lf 13893165199) (lf 1720444884831944766) (lf 15301640227)))) (node (node (node (node (lf 4630585349) (lf 15302197348) (lf 4630585349) (lf 4630585349)) (lf 8486322024707295297670) (lf 123709085556881) (lf 1157564758318907584)) (node (node (lf 7674638256168252850316) (lf 117661971955796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318390276241) (lf 1826911) (lf 3424567)) (node (lf 12282159239) (lf 106115691372719) (lf 13208364209916567142438) (lf 3408231)) (node (lf 18143888220177) (lf 7047094281) (lf 1974385) (lf 13087473688))) (node (node (node (lf 4764917767) (lf 12080472116) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 121510599237829) (lf 3547567)) (node (node (lf 15944596496389) (lf 139652339056726) (lf 15944596496389) (lf 15944596496389)) (lf 3557072917) (lf 140202833862863) (lf 3178821)) (node (lf 119307280507029) (lf 4362592289) (lf 128108608659625) (lf 3539313)) (node (lf 12953329817) (lf 1053962173398220994) (lf 1007715) (lf 105563585773596))) (node (node (node (lf 1677795333) (lf 16644489270) (lf 1677795333) (lf 1677795333)) (lf 1433647) (lf 118761685827734) (lf 3473689)) (node (node (lf 99516339658901) (lf 131956831289446) (lf 99516339658901) (lf 99516339658901)) (lf 1531963) (lf 193520556703776) (lf 3424597)) (node (lf 12550627475) (lf 1613893) (lf 62129722662989) (lf 3359103)) (node (lf 319523) (lf 6375989319) (lf 141303956185305) (lf 12080930868))) (node (node (node (lf 112710479093893) (lf 14362001475) (lf 112710479093893) (lf 112710479093893)) (lf 16040583343) (lf 1117015867454554264) (lf 3260715)) (node (lf 47832446984211) (lf 434205) (lf 13134568226422340206628) (lf 3375457)) (node (lf 12819112087) (lf 5839052807) (lf 69826572574767) (lf 117657408552976)) (node (lf 8412526040113556504708) (lf 1712209) (lf 140754603065534) (lf 1925155))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x111a47bc37d088d 0x1c0a1c1c383094a 0x136c47cc65d0e96 0xb0a47dc0c9026e) (w 0xb0a47ec0e903fa 0x240607488ff83ee 0x1122481c5e30bed 0x170421a49058852)) (q (w 0x1d5c37089078bda 0x1c5438b86390c76 0x15741b2853b0a0a 0xc7419382449213) (w 0x24362e085f69217 0x1cdc487c7550e25 0x1904373844c9223 0x1162489c13b0cb2))) (q (q (w 0x1d8437349158996 0x1a6a48cc6c1122f 0x247632c891b8ec2 0x247e1598137059a) (w 0x1d543a949218192 0x24962f687011247 0x24a62b3892789b6 0x24a495c2230689)) (q (w 0x3f409b492d8502 0x24c62bb85f4925f 0x17dc499c5c30599 0x18e431e87650d46) (w 0x112249ac6eb0dde 0xacc16649378b92 0x24ee21484369273 0x1d7a49ec11108b9)))) (q (q (q (w 0x43400b493f8ec2 0x250e03a8941820e 0x17b44a2c9230e6d 0x7040a749478b46) (w 0xc6c19282449293 0x25360df814e9297 0x1b6a4a7c4f10a31 0x254e37389518ec2)) (q (w 0x255646581c510ed 0x255e32087410b95 0x1d3c36649598db6 0x25763b086fe92b7) (w 0x254c21c495f8ebe 0x258e19b824492c3 0x21aa4b2c6ff09b9 0x259e0a781c1129a))) (q (q (w 0x133c4b4c3290c01 0x1c8c39e86ec92d7 0xca4190886092db 0x25c619a82d492df) (w 0xb624b9c5c50a01 0x1d5436e4975866a 0x21b24bcc70112ef 0x25ee40988770a92)) (q (w 0x25f631b86910581 0x137a4aec95d0dcd 0x260631b897f8e02 0x1b724c1c69b0595) (w 0x257422349819302 0x1c1e3848706930b 0x25d442449878d72 0x178c2f9498990f2))))) (q (q (q (q (w 0x26363a586de9317 0x17ca4c7c4bd08b9 0x264e22389918b82 0x17d24c1c6411305) (w 0xc342fb49958bc6 0x19924ccc5e3132f 0x6d43df46658e9e 0x40a4cdc14f129a)) (q (w 0x246c35841038ca6 0x267e0da8190933b 0x26863dd80e70f89 0xb2a4d1c29d0489) (w 0x64a134c26d04d2 0xacc160426d836a 0x269e3b08734934b 0x26a642280e71159))) (q (q (w 0x16d2318c6310cad 0x1bf436846578556 0x26ae11c83ab0d02 0x203a4d6c21305b5) (w 0xf9c4c949af8ba2 0x7cc16143e387c6 0x264e18282d887cf 0x6fc4d8c3290699)) (q (w 0x8e431a86829367 0x26d648684468d07 0x26de190821305a9 0x24f24dcc21300a9) (w 0x38441a49bb899e 0x17e24d0c9a101be 0x1d5434849bd8aee 0x202444c8016937f)))) (q (q (q (w 0x1c5c39e86e09133 0x270e0ab80b09383 0xcb412249c581b6 0x26064c0843c865b) (w 0xb624e3c7090dc5 0x75c43349c98642 0xaac11a49cb9142 0x7940f38230939b)) (q (w 0x1c763b0871c939f 0x179c2fb49d18e22 0x1a06340823893a7 0x27560e084c309d9) (w 0x17d44d3c9a70ebd 0x27661fa859c93af 0x276e14e81f30469 0x25024eec2ab0699))) (q (q (w 0x277e08887f11102 0x27860f382db0fc1 0x278e320869b059d 0x16aa4f2c74b0ead) (w 0x9d41a249e78e6e 0x34c00b49e984f2 0x182c45749eb81ba 0x7243e249ed90ce)) (q (w 0x5424f7c2ff13d2 0x85440c49f181ba 0xfcc24384d293e7 0x26d2269c1990322) (w 0x18e431e87650dde 0x129c165869f0d46 0x1d2c37549b5861a 0x111c4fbc76513eb)))))) (q (q (q (q (q (w 0x170c2e4899713f3 0x1b124dac4a7136a 0x27f638189fb8e96 0x280626e89ff874e) (w 0x1d9434fc74b0d3d 0x28162fb82cb1407 0x19f4503c7490c51 0x281c3674a098006)) (q (w 0x1362503c3ab0006 0x129c2234925924a 0x1b743aa86c29417 0xd02507c3a1141b) (w 0x171c1654a11861a 0x285615982ca9427 0xce250bc95f0bed 0xce60cc819305ce))) (q (q (w 0x18d43194a1981e6 0x18d617a879a8c67 0x6744c04a1b8c2a 0x14ec3d74a1d8166) (w 0x17343cb87a71436 0x171427e4a1f8ba2 0x1b7438984351443 0x157436187138c6e)) (q (w 0x286c1b287af0742 0x17442e687970f4e 0x287e3d08377143e 0x286c511c5d10f2d) (w 0x173c50f840d0f5e 0x1da438384d89437 0x17b42d085f2943f 0x1bfc3a8876509b2)))) (q (q (q (w 0x1b9c37586410c72 0x1c243774a25888e 0x240a514c6a3144f 0x1bfc3b284db067e) (w 0x1b9c37586410c72 0x55219fc429088e 0xc3450a4a2b814e 0x28be1868a04945b)) (q (w 0x1eba518c0cd086d 0x13dc2e54a338b66 0x17b421b8435057a 0x1b6c2e687a70bc6) (w 0x1d0c37386410ea2 0x129c22386e90c6e 0x173c3d0842906ee 0xaa404944f79446))) (q (q (w 0xb2c182834d0332 0x17843cc845508a2 0x1a6c3ca82150422 0x14c10087510c82) (w 0x1e6c1c28a1b0a46 0x1e5c27b87a305ea 0xd2227bc7b30ba2 0x86c511c2450632)) (q (w 0x16d413a82ab054a 0x17b42ad855d0f5e 0x10d251ac7ad03ce 0x13dc31c85c90dbe) (w 0x148c0298a350eae 0x1e6c2f18a1b0a4a 0x17343d3836505ea 0x1e843d985d10f2e))))) (q (q (q (q (w 0x156c51944f78b9e 0x137c2f683ff081a 0x18dc31c87010eae 0x1e3a519c6dd0dbe) (w 0x28cc21e80cd0372 0xbd43cd84f7033a 0x1e5c3d385e306ca 0x148c3d985d10b9a)) (q (w 0x286c2e787a10a4a 0x1e8c26785fc89ef 0x285251ac4291467 0x111c377863d0d46) (w 0x8543cc8a33060a 0x1e8451a820106ee 0x127c2e887970b9e 0x286c27b85fd0bfe))) (q (q (w 0x136a27bc7950a4a 0xd944364985930a 0x28ce1ae838e9437 0x28d602984cf07e6) (w 0x28de42a855d10b9 0x285251cc429088d 0x28ee3a886410d36 0x6bc51ec40d09bd)) (q (w 0x1c0451d882f147f 0x17f2520c7530c6e 0x16ca51ac525146a 0x136a521c5bb04aa) (w 0x11442fe4a4592ba 0x27cc42744518bc2 0x16cc521857293e7 0x29261f9838e948f)))) (q (q (q (w 0x173c23c4a4b8bfa 0x28a41674a4d8bc2 0x3f4159844d149f 0x1b22529c4a714a3) (w 0x18fc33146c98e12 0x29560dc834e8cc7 0x295e14e894b0691 0x296e0dc8a5994aa)) (q (w 0x22a40f382ff0f8a 0x20d417a88671032 0x10f252ec5cf0ba2 0x195c51b4a5f86ca) (w 0x157432b884294c3 0x6e452b4a638ab6 0x29960d78a1094af 0x18dc3598a57105e))) (q (q (w 0x295e14288410ea6 0x1dcc03083650745 0x210c2d982ad07fe 0x295c2f6855b0aba) (w 0x210a52bc5e306ee 0x299e2ad855d0b6a 0x29041ff85bb1085 0x20bc0d7830d09be)) (q (w 0x1d4c31b870114aa 0x79c52b8a670bda 0x20b429285230402 0x29062f185d1042a) (w 0x290252bc3650869 0xa145324a418d8a 0x17b45318a67105e 0x298e2f186b50eae))))))) (q (q (q (q (q (q (w 0x297c532c0c30f75 0x298c31c86df1482 0x148c2e8882d108e 0x137a520c2150a4a) (w 0x173441d4a6387fe 0x1d5a520ca4114cf 0xbd443c4a69931a 0x29b652f885494d7)) (q (w 0x1894335836503e1 0xb3c07c80030c46 0xbf40ee802514da 0xd4c2e4842d0582) (w 0x1a4c36f843d086e 0x1d5c32086390d36 0x297a349c0c90ea2 0x296c3e54a6f8192))) (q (q (w 0xa52dc86d11a6 0xd5c538c62b0c52 0x7b411c85cb0cfa 0x3d407c81dd09f2) (w 0xb2c16782c10626 0x18f434d87410d2e 0x29bc36d86e30c82 0x3240f382b314b6)) (q (w 0xbfc17782fd05ea 0x85434985ed0a9e 0x212252dc5e30402 0x17b42ad8a5b14c2) (w 0x8042f182f50d26 0x1a4e10a85250a46 0x156c2ae865711e5 0x28ec18283468caf)))) (q (q (q (w 0x1b6c18289829477 0x17b42e08437068e 0x195c15980c91476 0xd944c0465791b2) (w 0x1e3447981ad0826 0x80432b82a90556 0x85443080c90a4a 0x1744520869311b2)) (q (w 0x1a4c53585cd0a46 0x195e2e88a410b9a 0x1a4e21e8a0d0745 0x13dc51a86571055) (w 0x254c505498394ba 0x10da51dc429086e 0x1a4436e82c10b92 0x296e1ff85b29483))) (q (q (w 0x157427d88270742 0x1b0c3ab85ed0ab6 0x1b7436f86370c72 0x173440f8365087a) (w 0x29860d684de89f7 0x16cc15783ff0ee2 0xbd42ad88130b6a 0x18e438087570bda)) (q (w 0x209c36e86df0c6e 0x3241b28909087a 0x29ce2e6881e8b67 0x260c2f184fb0b66) (w 0x149429183770192 0x13dc51a8a5d0cae 0x16ce0ac819489f7 0x28d452e8657135d))))) (q (q (q (q (w 0x20ea27dc4fb09ee 0xbd4407465786ca 0x26be34187329307 0x17b41ff855b0b6d) (w 0x1c043ab8a5d89be 0x1b7436f86370c72 0x1bfc3a88a5c94eb 0x29de1b2885494bb)) (q (w 0x195a53cc3c50bd9 0xa141a04a7b8ba2 0x29763588a5d14fb 0x29ee17a85cd14f5) (w 0x29dc10a8365103d 0x2a06059843c94ff 0x203a541c40f0ee5 0x18fc3524a858192))) (q (q (w 0xa1435983408d4b 0x10d436e8a750c6e 0x190434d82cb0b92 0x854416830d14ba) (w 0x149429182011306 0x17bc19d861f035e 0x178c17a8a7b09aa 0x297627d84f70ba2)) (q (w 0x18e436f8a850879 0x210a53ac5ed0eae 0x20bc2ae8a7b8c2a 0x18544094a859076) (w 0x29d440f855d104e 0x29d610a85e30b9a 0x29fa543c3050be9 0x29d61628a750b9a)))) (q (q (q (w 0x269253fc15902f1 0x18fc34c49a58192 0x18e43ab85ec8c7f 0x29b430a86df146e) (w 0xd642e546999092 0x10343494a6d86ae 0x740f688d5004a 0x18ac3148a6d0006)) (q (w 0x153c0ee82390cfa 0x269418980f901ea 0x1a5c16582cf0bda 0x18f434d87410eae) (w 0x1b7c37186410c72 0xbbc17e82b30db6 0xd12314c0c90bc6 0x6b418287830552))) (q (q (w 0x196c34e813d0596 0xc4c2548a048c57 0x19e436582390756 0xb3c09784de8dbf) (w 0x18dc34e87010c56 0x189433581f11482 0x10344f4821b0dbe 0x23443e588d50372)) (q (w 0xd9c1b283610fee 0x10f421b83530856 0x79c1bb86150c52 0x80415982ff00a6) (w 0x3242f182ef05fa 0x7b45048238825f 0x269418980f901ea 0x1a6c34b82cb059e)))))) (q (q (q (q (q (w 0x1b6c37186410c7a 0x218c4388a1b087a 0xbbc097886d0fc6 0x32434c82b305fa) (w 0xe82097c5e30402 0x14ec20686370d86 0x18542f688430ea6 0x20ec4178a850cae)) (q (w 0x29d42e6812f0c53 0x13ec27b85e306ee 0x27f426f412f94ba 0x18de2068a608c57) (w 0x21e231ec9831025 0x6741a246df8c0e 0xd94507843c8e83 0x23cc46c853b081a))) (q (q (w 0x14ec20683a09307 0x10f4370863b0d8e 0x182c4368a1b10ea 0x185436f463b9306) (w 0x32417a812f0c76 0x13ec27b83770576 0x19f411c463b8b9a 0x17b453484368cfb)) (q (w 0x10dc2e085ec8dbf 0x13f24c1c6db0ea2 0x67409e49e98b7e 0x1b3e36783aa9413) (w 0x1b0a097c5d1025d 0xd941d085ed1246 0x1f4c29d840d0aba 0x1cf439d4a418f96)))) (q (q (q (w 0x16ac52ec7050e77 0x27f41d04a6189be 0x29d629d8a6d89be 0x29d2544c40d06ca) (w 0x20bc42181af081a 0x20ec32b860b0c0e 0x18ec09785d1108e 0x13dc1bb84fb0b9a)) (q (w 0xd9429d83a0825f 0x29d62e888468c77 0x1324545c15b0911 0x2a3e2068980951b) (w 0x1a4634887550cb5 0xb02548c90f0d85 0x1cf43634a938192 0x299254ac65f0d8f))) (q (q (w 0x1e412e4a658192 0x2a665068438952f 0x1dc254dc15905d1 0x23e426f4a9d80c2) (w 0x68c3df4a9f827a 0x170c2fb4aa1835e 0x2a964bb865a9547 0x188e31286230005)) (q (w 0xd12312c1570329 0x68c26d4aa78642 0x2aae527844a9553 0x17fa556c0fd0566) (w 0x182c4154aaf8646 0xcfe253833e9563 0x2612559c7011479 0x2a9409b4ab58852))))) (q (q (q (q (w 0x7845494ab7886e 0x17344594ab983ba 0x2af60e183449577 0x1b6c32086e70895) (w 0x8544094abf886e 0x2b0e10888129583 0x1972562c2151055 0x26d43eb465d8e96)) (q (w 0x29145054ac78f7a 0x10a45054ac9894e 0x161418489ae9597 0x2b362f985f704de) (w 0x228a567c5c90895 0xbd44f64ad18b9a 0x4f2529ca5315a7 0x294c4f94ad5818a))) (q (q (w 0x20d427b820106ee 0x27ce09784fb0ba2 0x1854529c2f510cd 0x2b660dc834495af) (w 0xbfc16587c5060a 0xacc26a85ef0c3e 0x80410a884f15ae 0x1ce42d5828515a6)) (q (w 0x1b1432086390d36 0x22ac451855d0d82 0x6240bc463995ae 0x28c04d84250796) (w 0x6e41a2894b00f2 0x187c17f82a90f8a 0x1843be8ad30bde 0x14ec31c83a700ae)))) (q (q (q (w 0x22ac20685cd1146 0x227c1c2881915ae 0x22a441a84fb13e6 0x13dc0f384d506ee) (w 0x134a097c5d1025e 0xb2c167830501e6 0x13de0ab817689a7 0x27a27dc3f7071d)) (q (w 0x257426e463980f2 0x4ea4f9c44d0c83 0x129c4154ad3952a 0xcbc3024ad79036) (w 0x2b06560884895b7 0x137a097c5cf025d 0x10343204987930e 0x129c427885d1596))) (q (q (w 0x1c2438c85048c83 0x2b7e035809c95bb 0x1092517c2b3145d 0x2b86050809b079e) (w 0x2b8e45d89b510b9 0xce403889430139 0x6c456387751287 0x26d4320819d0352)) (q (w 0xd741bb81e70402 0x1dfa320c33b0bde 0x6a40d887c71286 0x1c405049438676) (w 0xd04142828d0efe 0x71c3bf49439286 0xd04179828d0f8e 0x1d843588943033a)))))))) (q (q (q (q (q (q (q (w 0x21441868a2d0d36 0xfac1f981e70c82 0x14c1ae838f07ee 0x8041bb8ae30bde) (w 0x134e15984d28c83 0x1c243778a190895 0x21841bb84d30d46 0x5da269c8bf0852)) (q (w 0x1854479469b82b6 0x6d40a5494390f2 0x2b1e3eb8a1993d6 0x2b24059819d0295) (w 0x3cc17f8ac71476 0xddc0f382011556 0x10a4159805306ba 0x1bc40d4ac78bb6))) (q (q (w 0x6d450c815113be 0x2b1c17f87c713d6 0x4bc029835d03ce 0x88c0a84ac78bb6) (w 0xd143e2821b13d6 0xc140df82ff13de 0x8044da8a0510ce 0x14c1ae837703ce)) (q (w 0x129c2f182b30bb6 0x2b1c2e7889f115e 0xbfc3e249b5825e 0x79c0888a1913df) (w 0x176c2e7805306ba 0x185417f8a40958f 0x176c50c85cd06ee 0x29060f3835d00a6)))) (q (q (q (w 0x1f5a571c2ff0f7d 0x2b8c5178ae585fe 0x176c50c82011482 0x28be0f3835d00a6) (w 0x127c51785e315c9 0x79c088845d1432 0x2b1c2ed805306ba 0x2b2a4dac12f136a)) (q (w 0x1d4c42887550dd2 0x28dc0a585ed0222 0x1a6430a81bf0166 0x176c2e683771092) (w 0xbd42f185cf109e 0x1a6609789b510c2 0x2b8a3a9c0b3086d 0xd742ed8a1905ea))) (q (q (w 0x26d608782d90642 0x1a62517c55d0bd9 0x4bc02981e7136a 0x16140f189ae8d33) (w 0xaf41ee826f0b96 0x153c12885a105de 0x17b426c85f31206 0x1d4437f87650e8a)) (q (w 0x1bbc3b0874b0e12 0x2b2c51d86e70dd6 0xf7625385e30852 0x1bae1ae84571491) (w 0x1bea377c95d09b1 0x2b7a4adc3ab12b6 0xbd443449af80ea 0x55c0378016936b))))) (q (q (q (q (w 0x55c0c94a418292 0xfdc4d780171282 0x25061ae83f307d6 0x1b7421a85cd1435) (w 0x10a426f87010eaa 0x112a4d7c875081a 0xb4e1698ac79452 0x52a4f5c9eb1481)) (q (w 0x27ac0b280ad0bb6 0xacc16980f30326 0xc1419a88490436 0xedc1fb8ac30c0a) (w 0x2b6c4d7819d071e 0xd741bb81e70402 0x26d4214852500a6 0x181c30582f5025e))) (q (q (w 0x14c1ae8a490d32 0x26be2e7886685a7 0xb4e16986990c16 0x13ee029835d09f5) (w 0x227a169c2f505a5 0x11b44dd4a418b9e 0x4bc34c82d31493 0x1a6617d87ba85a7)) (q (w 0xd740f381111432 0x286623685d100a6 0x178c50c85cd0c51 0x17441bb8a49108e) (w 0x28662e788348c53 0xb4c09785d10c52 0xb4c108880e8c53 0x1dcc4a0838e9493)))) (q (q (q (w 0x6740d481b10f76 0x2506029835d03ce 0x127c19f8605108d 0x173c41a8941156a) (w 0x27aa561c83706ee 0x3cc3dd826d036a 0x1d84373844b05f6 0x27ae20984df0dfe)) (q (w 0x1c411a82570135 0x27ac3b981bd053e 0xcd4122821b09f6 0x2ad424f8ac315b6) (w 0x181c4218a491282 0xddc0f3833f108e 0x2104292805306ba 0x4bc2e788350852))) (q (q (w 0xb4c31488370a46 0x178c2538a2484af 0x182c30a88471086 0x20d42148257105e) (w 0x18a41698377106e 0x20da12bc5d10b9e 0x86c1bb833f0c82 0x2a22169c05303ce)) (q (w 0x236447984d3033a 0xddc10082d3108e 0xe3c1fb83f309aa 0x21a2169c05306ba) (w 0xb4c417887907ba 0x190445742d386ee 0x86c169883510ce 0x2962169c05303ce)))))) (q (q (q (q (q (w 0x178c49244d38392 0x13ee253840d0aba 0x227c45188af1156 0x28ec0b58ac88c53) (w 0xbfc41b88470852 0x1f5c1ee87c68c83 0x134c31486410f76 0xfac2fe8a4705a6)) (q (w 0xe3c1dc83ad07e6 0x173c2f085cd08da 0x14240f3821b0ba2 0x148c029835d06ee) (w 0x86e12b812f0a4a 0x142440d83dd101d 0xb4e415846d06ee 0xe3c1f985fd1032))) (q (q (w 0x173c2f085d108da 0x148c029835d042a 0xe3e12b812f0a4a 0x20ba269c5cf1031) (w 0xb4a314c3dd067e 0x17fc26985e10ba2 0xe3c10d821104f2 0x148c292812f04ae)) (q (w 0x233423a85e0825f 0xd742288a4a8437 0x2ab210dc0530436 0x267416842578852) (w 0x95c45742d38682 0x1784234846f117e 0x23344308a7506ee 0x86c51a82010f66)))) (q (q (q (w 0x2b142918525025e 0x185c535421b946a 0x95e10d812f119a 0x29d21c7c3eb09cd) (w 0x1d84388425784ae 0x174417a883888a3 0x1824305864190d6 0x86e097821b04ae)) (q (w 0x16d212bc10f05b1 0x11e24a0c5bb079a 0x275c2d2499d870a 0x27ae22c883693af) (w 0x112c512c5c50a31 0x2926061893a946b 0xd241a782a31215 0x296620883a69497))) (q (q (w 0x1d7a53ac5770be5 0x1d2c3b24aad88a2 0x2b0e29e852c956b 0x2b162e882d71059) (w 0x1c5256dca0d0751 0x12e422c49e593ca 0x2b9e259845895bf 0x2262574c11d08bd)) (q (w 0x254c21b4aeb823a 0x130c3004aed920a 0x2bc650d843895df 0x2bce28f896d0895) (w 0xd3a4c4c0f31311 0x1d5438f4af583a2 0x14402982da95ef 0x2bee1fa859a95f3))))) (q (q (q (q (w 0x26aa57eca910749 0xe9257fc5810b06 0x1d2c39c49199232 0x2c0639085a50e73) (w 0x146a581c2790439 0x1140a74b019602 0xb6457c8b02960b 0x2c0e08b845f05b6)) (q (w 0x2afe214837d157d 0x13c42bb855d1601 0x27464e884fe9603 0x288a583c9110b49) (w 0xa661a782a50532 0x1c52511c5bf0a31 0x270427e47158e96 0x2ad655a87209613))) (q (q (w 0x252a3afc9510ebd 0x25461a4834f054a 0x1b72391c73d0e45 0x195c21c46dd95ee) (w 0x13b2585c42915ef 0x45c4f04b0d897a 0x12e427649e19606 0x12342744b03882e)) (q (w 0x254c21a4b0f8966 0x2c4e2ba85fc9623 0x1b8a1cdc39b0a09 0xb6a371c55d15ba) (w 0x148e08b845f0a46 0x1c5a56ec0f305b5 0xa40a547178e7a 0x15042f04b15829e)))) (q (q (q (w 0x1b1258cc613162f 0xa8c4a546c58e72 0x14b239cc349069e 0x91258dc20106ee) (w 0xc8c16b4b1d8632 0xa401582c2963f 0x22ac2bb88a49643 0x140422886e69647)) (q (w 0x13c41be83650896 0x1b9e023852c88a3 0x25162f689450b55 0xa592c4110751) (w 0x178c4a246338c66 0x2c9e1828348928b 0x146a594c21905b5 0x21c0504b2b8e3e))) (q (q (w 0xcb6199832c965b 0x15dc2d486c5074d 0x13c428d43338822 0x2cc625d845c965f) (w 0xb5254cca990749 0x1812599c201060a 0x1af435d4b358aea 0xb5413d81988d77)) (q (w 0x10442d5427b8662 0x2ce621180a2966f 0x2cee1be84f10a39 0x2bca59ec32305b1) (w 0x26a579c57706fa 0xd3259fc0450096 0xb5a5a0c1c51296 0x1b8c21c4b43809e))))))) (q (q (q (q (q (q (w 0x1c863a587208dc7 0xb523a5c42915d9 0xddc22f4aed8642 0x2d1e0878974968b) (w 0xd3a4b1c9630c01 0xfec4964b49854a 0x16762ac859c925b 0xe322ccc5590b31)) (q (w 0xd741c8438d86ba 0xdce1ad83728723 0x87a1adc35b06e9 0x79c10e421f83ce) (w 0xdd62ac859a843b 0x15ca2b8c5570ae1 0x7940ff45578aae 0x15ce2ac89d883ff))) (q (q (w 0x15aa2cdc55915f5 0x77c104456b8a9e 0x82e0ef820a8413 0xdba15cc1e10571) (w 0x7740f7436f86a6 0x161e2a8858683df 0x13ca2c2c5510b09 0x7740f844f38aa6)) (q (w 0x26de08f89b683e3 0x26224ecc5371675 0x70c39c498981fa 0x2bee29a8b008e73) (w 0x2bca1f1c4ad07c5 0x154457f4af38a72 0xcce29c833295ff 0xa4f0c2c513c1)))) (q (q (q (w 0x189c001462f8c5e 0xe31680028c4f 0x8e2054c64b0151 0x19ec11c462d8cf2) (w 0x8e633f82388c97 0xae2139c68504e5 0x1b2c1d542b98d1a 0x19ee36683aa8cf3)) (q (w 0xeaa33fc6d10755 0x1b541e343ab8da6 0xfa636b83e8878f 0x120a342c6f30905) (w 0x1be4241468d8dea 0x120e37b84828d97 0x13ca366c70d09e5 0x1d0c2e544f38e1e))) (q (q (w 0x1b4e3a385ca8da3 0xfa22e5c7450b95 0x1d8434243e98ec2 0x1a363aa868c8d0b) (w 0x1922368c7550da1 0x1cf413946498e7a 0xf1e39e83c684e7 0x1b2a330c7090cc1)) (q (w 0x1af405446cb8e12 0x19463a686508153 0x19e2316c74d0c59 0x1d3c31346798e9a) (w 0x192e3a7864a8c4f 0x193a33dc74f0cf5 0x1d24336464f8e92 0x19d63a486748cdb))))) (q (q (q (q (w 0x1b3215cc7490571 0x1cc400146bd8e92 0x8e639882388007 0x199a322c6fd0c89) (w 0x1bf433446678dfa 0x18be37e862e8cd3 0x19c233fc6fd0cfd 0xed400b46718d5e)) (q (w 0x1abe3f38016876b 0x5a366c891002d 0xd7400b435186a2 0xebe1d7801686bb) (w 0x5a1ddc3bb002d 0x222400b46d5902e 0x1bce43e80168daf 0x5a37ac865002d))) (q (q (w 0x225400b46f7913a 0x1bf644080168df3 0x5a384c84d002d 0x1e7c00b470d911a) (w 0x1cc644280168e1f 0x5a39ec833002d 0x1f0c00b47438ef6 0x5600a83be802f)) (q (w 0xefa005c00b077d 0x76c35740118022 0x1abe40086cc877f 0x13ca1a8c7e906a1) (w 0x78c35e44f383c6 0x1b363ed86d48d7b 0x1bca36ac7f90dad 0x1f9437a46d78fda)))) (q (q (q (w 0x1bd640686f68de7 0x1bf237bc8050df1 0x1f8438446f98fe2 0x1c263fe870c8dfb) (w 0x1cc2386c7930e1d 0x1f7c39e470f8fea 0x1cf63b787428e63 0x114200bc7b7002d)) (q (w 0x5444c44518a6e 0x1d0e475800b0022 0x1d1608981091131 0xb323a3c2150a59) (w 0x2cda3a4c76b0d4a 0x20f23a6c28d0aba 0xdfc538474f86fa 0x1d56224844d0862))) (q (q (w 0x1d8642185771079 0x1a623b7c36511b1 0x424398469985ea 0xa8c58e477b8226) (w 0x1e7e1a78349052e 0x248c27f85bf0bd9 0x10ac50347c3921e 0x30c21e47e7885a)) (q (w 0x20ce0618980902f 0x4f4426caa50879 0xea243ec0c310cb 0x7a4280462b8c56) (w 0x10d405985c50586 0x25dc4878881887a 0x222609182d8910b 0xa5e15182970489)))))) (q (q (q (q (q (w 0xd12446c0f514e1 0x128c4e94891860a 0x101420583aa912b 0x15d424f85fc8817) (w 0x55c08d80b0913b 0x1e2a503c0d913a7 0x2c0640488eb052e 0x225458ec95f09b5)) (q (w 0xadc1664b378946 0x27225a5c0f51677 0x2d3e42f8b4d8246 0x10da5a8c4a309b5) (w 0x1bfc4bb893f121a 0x1efa486c4db0e02 0xea25a9c777036e 0x131c3a146c58d8a))) (q (q (w 0x2d43174b55899a 0x13c42bb8518816b 0x4400a86f296af 0x1d40514b598016) (w 0x2d762e182ca96b7 0x21c5afc0790135 0x78c27f87f696c3 0x3e44464b6383ba)) (q (w 0x2d9649f8658911b 0xd64443855d09f9 0x1a9c1814b6786a6 0xd14191861a8d4f) (w 0x8e43564b69869e 0xd6a11cc2e1062e 0x17b218bc3d3005e 0x48444c46ad8aaa)))) (q (q (q (w 0x4945754b6b8236 0x98c13285f495d7 0xd5c1a9843496db 0x2dc60dc89b096df) (w 0x98c1308b5d16d9 0x26c630789b096bb 0x180233cc6790db1 0xae433e46d9866a)) (q (w 0x98416842b985c6 0x153c35642e384c6 0x159c1b587128d5b 0x2dd60dc89b096e7) (w 0x14725bbc4cf10f1 0xb325bcc03d007e 0x16242dd4b7b8b8e 0x2dfe27884fc96fb))) (q (q (w 0x2e062aa85510be5 0xea25c1c4f116f1 0x4436a4b85881e 0x18825c3c00b002a) (w 0x188630086050b12 0x116a16ec12305b9 0x21cc5ac4b89893e 0x2e261bb8b8896b3)) (q (w 0x2e2e2a7855309f9 0x27a5c6c5e90be9 0x2a1a5c7c08d0836 0xe141fe4a878aea) (w 0x1334046841b0b16 0x2e46307896887fb 0x1cae33f872b0ad5 0x5400580110df1))))) (q (q (q (q (w 0x27f41d44b939172 0x2bac22e49fd89ba 0x27fe4ff84de95d7 0x116a5cac42b0869) (w 0xea25cbcb6b16aa 0x17fa5ccc65f0d8e 0x2e6e30782a51216 0x13f25cec3690749)) (q (w 0xc4c34049e593ca 0x2e861bb845a973f 0x17f258ecb1d1205 0x2e963038ba38b12) (w 0x19fa5d3c6a50e4d 0x1b3a5d4c4a90946 0x226a5d5c4a90946 0x48c4ba4bad899e))) (q (q (w 0x15642fe88ee975f 0x2ece1bb84609763 0x13f25dac55d0e25 0xabc1a74bb7921e) (w 0x2eee2f285ec9773 0x10da5dec91b05a1 0x17d25dfc4db12f2 0x9fc2cc4bc1927e)) (q (w 0x2cba5e1c6010bfa 0x257c2f94bc58aea 0xcbc2ff4bc789b6 0xa6e153829b048a) (w 0x26a153c5910bfd 0xa6c2dd4591810e 0x2e160308b848537 0x10041d083df09b9)))) (q (q (q (w 0x2f2e0f785009793 0x13f25e6c3990275 0x21ea5e7c3630ace 0xd4c1d04bd196de) (w 0x271c21a4bd386aa 0x159c1b5890697ab 0xb3a5ebc92312ee 0x19f4317888d040e)) (q (w 0x1cbc2c34bd98d02 0x284013809e8b0f 0x2f6e26284588e5f 0x14a25eec24f03dd) (w 0x86e2f785270436 0x1baa5efc3f50721 0x103426c46eb80a2 0x12741d8849897c3))) (q (q (w 0x12760d189268933 0x2f8e0d6840f09b9 0x251a5f2c1a909b5 0x1d8a5f3c5770bc6) (w 0x178c4eb4be98da2 0x43436649d78aba 0x1cec2d14beb820e 0x1da42fc4bed8dda)) (q (w 0x1044362874c97df 0x289c3b485f48d8b 0x2e6e2c48b9a8e9b 0x263e2358111131d) (w 0x1b9a5f8c06b084d 0x245c22446e7808a 0x1140a64bf38dfe 0x17042244bf585b6))))))))) (q (q (q (q (q (q (q (q (w 0x2fce5f984da97ef 0x5425fcc11708b9 0x181c2f04bfb80d6 0x11741f9839097fb) (w 0x4340a74bff88be 0x137a600c065037a 0xd2252ec5a914ba 0x542601cb491216)) (q (w 0x1462602c14b0086 0x22761be88f7113a 0x23da603c60f1365 0x1362588c3651622) (w 0x4bc2944c098dfe 0x289c5f74c0b8a4e 0x5225f7c8f70aee 0x1b32606c0dd00d6))) (q (q (w 0xb62607c119023e 0xfe42cc4b439686 0x156c1ff85b89823 0x205e1b288168b73) (w 0xb62609c37d0899 0x3056191860108a6 0x302a50bca1709b5 0x3ec3194c178a7a)) (q (w 0x1b3c1d5875501ee 0xde41f183e89833 0xf8e49f89170afa 0x1b3a1f4c96d0a31) (w 0x147260dc1ef0cda 0x269c2d14c1d92da 0x307e1948348934f 0xa5c1a24c218372)))) (q (q (q (w 0x182c3004c238386 0x309e0308b24984b 0x28d648b871d1469 0x28d651a86c1074d) (w 0x10e2614cab50be9 0x288421c4c2b9612 0x13c429a84fe9443 0x12842178bf2985b)) (q (w 0x30c607e844a985f 0x21f2619c61709d1 0x213409b487d8346 0x30d606181a3109b) (w 0x30cc61bc2fb10c5 0x56c3e08c351106 0x21ec079835302fa 0x1214243845d0b9e))) (q (q (w 0x30ce0eb8c329873 0x1e7261dc06f13e1 0x56c08887c10346 0x1846118778987b) (w 0x10f43728663026a 0x6143e080c30346 0x1fa4079815b02c6 0x4d63ce8353111e)) (q (w 0x18411982a90ef1 0x56c3e0416380ae 0x4bc0b1887d187f 0x4d423083910a8a) (w 0x1194441879d10f6 0xedc1a9846908da 0x1e7209ac815090e 0x4d422e8c390222))))) (q (q (q (q (w 0x11b449e4135890e 0x30fa49ec48702c7 0x1e741a980f3186a 0x8cc35d8a7c986b) (w 0x21f421e80570dca 0x4bc61f81af0186 0x30d423083910a8a 0x1e7461c846510f6)) (q (w 0x121c1db8353127a 0x4d4431830d102a 0x11a461c41359096 0x1e7249ec1351106) (w 0x4d4441893d131e 0x24f62a28390826b 0x224c4438c3d1511 0x182430385cd1106))) (q (q (w 0x173c43d893d0bc2 0xd54236845d08b2 0x226c40a8487076e 0x30e43ce4a7d826a) (w 0xca46124c3994fa 0x1b84363863a987b 0x3242e68439110e 0xd4c1ab83551062)) (q (w 0x2e94449840d0ba2 0x226c24383b70722 0x220c53e879d026a 0x30e4232887b08d2) (w 0x4d461a8460826b 0x11a4232888310f6 0x4d62438a7d1872 0x29f6374897716dd)))) (q (q (q (w 0x21fc1aa83571862 0x30e60608136986b 0x21ea61fc1af026d 0x30d661a8c418b9e) (w 0x310e253830d1269 0x224c622c54b1029 0x14cc1d0840d188f 0x3126363835306aa)) (q (w 0x56c1948c370f81 0x245c505889b0c02 0x173c43d8b6f0db6 0x21fc243835706aa) (w 0x6a451e4c4b826a 0x56c43188930f82 0x282c44d860b0c0e 0x1b6c4bb89170e02))) (q (q (w 0x31361ab835516de 0x218a627c5cf10f6 0x313c4418c330d32 0x542619c485090e) (w 0x184c0e084e717e2 0x313e2ba8c1697e3 0x220c625cc4d1895 0x173c43d887f08ea)) (q (w 0x212c09a8c350f3a 0x21ec625887e989b 0x13a2625c1350b9e 0x121c24281c11866) (w 0x3745f884e89867 0x5841a88c330396 0x313462588830ba2 0xedc4258c350f3a)))))) (q (q (q (q (q (w 0x21fc24284870762 0xd546184135826a 0x129c5f2416186ae 0x180c1408198890f) (w 0x2fc6618887e97cb 0xb0a09ac135112d 0x119c4dd41f983f2 0xe3e25c838e9867)) (q (w 0x30d600a800b06a1 0x15c1d24c4b882e 0x31460df814a989b 0x180a625c41d1895) (w 0x245c5654c538986 0x11b421a887f0db6 0x31561a9835706aa 0x1c6a62bc41909d9))) (q (q (w 0x6fc1a4471b8c7e 0x11741f9845e98b3 0x11d40eb814a98b7 0x317e232845c98bb) (w 0x522556caad09f9 0x225a630c1bd00e2 0x28f44494c638b9e 0x218a633c60718cb)) (q (w 0x319e3058c67035e 0x17f2634c2b312ad 0x1e744bb870118ce 0x118423683f516de) (w 0x20c2635c4cb08ba 0x255c1598c6d8ba2 0xd5c5b786db18df 0x31ac44d85e306b2)))) (q (q (q (w 0x61e0c3845898d7 0xd641ab85e318dd 0x222c29c851898df 0x15d42c785931126) (w 0x31bc44d8c670c06 0x11b4229879d030a 0x1b6c38e835906aa 0x31ac5b789770e02)) (q (w 0x21ec441884b112e 0x614301445398c6 0x225c4dd879d18ce 0x220c5b789770e02) (w 0x226a633cc6310f6 0x1bac1fa8c6718de 0x2dbc36d8453030e 0x21ec441884b18d6))) (q (q (w 0x2f4a0c3c89718c6 0x21fa229c6e10d8e 0x31bc36d4187830e 0x2e940d18c648dd7) (w 0x1f0423683910f3a 0x31960ab845d08c2 0x5941738c25186d 0x18ec4434c378f82)) (q (w 0x1b1c20685cd06aa 0x258a633cb6f0dc2 0x25024b1c88f0fd2 0x146440a85750542) (w 0x31ae29b835906aa 0x17344438963188a 0x224c3038ba51116 0x1c7461b815918ce))))) (q (q (q (q (w 0x21ec4418b6f0db6 0x223c63283510016 0x220c5b789770e02 0x14cc28c4c6590f6) (w 0x222c443857518d6 0x181c5d285cd0c06 0xd2a633c35906aa 0x218c3bc860b052e)) (q (w 0x103426f81af035a 0x223c3f48c671126 0x6bc612886298cf 0x258a635c40d09be) (w 0x319c63588930c0e 0x258c0ac8c3692c7 0x6141a8879d0016 0x3194057811102fa))) (q (q (w 0x21fc44786eb1136 0x25dc38086db0e3a 0x5f643d888316de 0x2dbc0be86eb1759) (w 0x212c0c3887f10f6 0x5f66318897026a 0x14dc0c3c5cd110d 0x224c29d81868dd7)) (q (w 0x127c375888b174a 0xd54565889b1472 0x2dbc36d8917112e 0x5f4631887b1106) (w 0x222c2ba8518830f 0x1de43038ba50536 0xffc206840f1126 0x226c624818717a6)))) (q (q (q (w 0x1b1c51c8acb093e 0x1b6c37089170e3a 0x318c43d817d16de 0x223c3f483551106) (w 0x312a0bec89706b2 0x114c21a4187911e 0xd4c1ab849110f6 0xa6c2e7849a8537)) (q (w 0x275427483ff0796 0x130c30484750382 0x114e36383a48537 0x2f444188c690db5) (w 0x226c2f185cf0ba2 0xa6e1ac83570536 0x146439286c917a5 0x1c9617a8c6c8937))) (q (q (w 0x11d44b1c6170bc1 0x1c96392886293ab 0xa6e14d853313aa 0x2f4e2f18be91331) (w 0x178261bc5451029 0x31a43884c45988a 0x17442e68b671062 0x212a624c35906ae)) (q (w 0x5f444b81350536 0x1ba44bb8bd0826b 0x11a4237887f1862 0x184c622835706aa) (w 0x30de61b888a8537 0x312e38b87590bd9 0x318e443855d16ce 0x2fc2227c0fd089d))))))) (q (q (q (q (q (q (w 0x31244494bf188d2 0x1e740be88970536 0xa6e2f1884b026a 0x2fc61ab835517e1) (w 0x113e1ab8355089d 0x289c22784bd10fd 0xd641ab82b30b96 0x13aa632c49f0bc6)) (q (w 0xacc2e54c6783a2 0x31a62f1835906ae 0x225a635ca2718da 0x258c4314c6f8ba2) (w 0x2fc4637883105ea 0x212c14d853318d6 0x4d43ce817d112e 0x12ec0c286008537))) (q (q (w 0x25840b049639662 0x21ec064896310fe 0x212c1a983570b9e 0x226c30481350f3a) (w 0xa6e44b817d0536 0x21ec0b080c912c1 0xd5c234846f10fe 0x2c4c28c496186a6)) (q (w 0x258e1ac83550e3a 0x212c41889610535 0x225c0be81350f3a 0x117209ac8970ba2) (w 0x133c0bec45900a2 0x2d5c44d8bd108ca 0x1c4438c871d138e 0x221c445889316ce)))) (q (q (q (w 0x20542a485450a96 0xa6e299813506aa 0xe1e090838708b5 0x226a4b0c46502f9) (w 0x221c634853712c6 0x17442e685db1062 0x2c4e5b786db138e 0x226c17a860b10c5)) (q (w 0x32421c89c718d2 0x5f2598c35306ae 0x25864b0887b1626 0xd5c1598bd31759) (w 0x2584636849f06b2 0x2c4e023845e92c3 0x45423681bf029e 0x21ec5988830975b))) (q (q (w 0x2cc62f085cf0ba2 0x14dc4ab85eb09f9 0x1c5c41888870566 0x1b6c37085d10b9a) (w 0x2cc4232887b16de 0x25844318bad0f3a 0x212c1ac835306ae 0x20524b0c29b026a)) (q (w 0x2cc61c5852d042e 0x222a5e8c38b0a59 0x4d414d89611662 0xa6e027845e826b) (w 0x244627e89110b45 0x258630083290e49 0x1c964b0860b0e49 0x173c43d8a7d1471))))) (q (q (q (q (w 0x1c9424f896186aa 0x312209ac13510fe 0x1c962f085330bc6 0x31a253ec1bb09d1) (w 0x173c418887b17aa 0xd5c09a889b0ba2 0x10e209ac84b06a6 0x2cc61a983570192)) (q (w 0x1b8429d871716cd 0x221c2c48b6f1126 0x2d9a5e9c5cd0436 0x221c29d83a11522) (w 0x31b25eac35306aa 0x1ba44bb8b319662 0x18409d416182c2 0x224c15685ba97e3))) (q (q (w 0x103c20685750ef2 0xd541d0851907fe 0x1bae375835906a6 0x218c624c4a71331) (w 0x27dc30386151136 0xd54303889b1416 0x2dbc6204c6986ae 0x8ca635c9771883)) (q (w 0x252c1a24c6f80d2 0x31ce15986d098e3 0x225a63ac10d0291 0x130c2754135826a) (w 0x61e008818698ef 0xd3261ac0111869 0x61a63cc22d04f2 0x30d20c3c417111e)))) (q (q (q (w 0x96c2b8488f911e 0x12cc25c888e8ae3 0xfb41f78602986b 0x31ee17f87c08c07) (w 0xbfc4184c7d8926 0x31fe24987c10ba2 0x218a640c1c109dd 0x321630b8c8385ea)) (q (w 0x31fc2e888311902 0x113c63586e898ff 0x319444d84bb10fe 0x13944258897093e) (w 0x31fc3ce8c8518fa 0x113e44b8c6d112e 0x127c61a8a3910fd 0xd545ab889b12c6))) (q (q (w 0x30dc443871d122e 0x225c2e785cd10f6 0xb32227c533089e 0x3f4272c2b3061a) (w 0x28e62468c7a92c7 0x113e44b844f0bc1 0x221a61ac5e1112d 0x31962e68b670a6a)) (q (w 0x31ae14684110b51 0x113c3888c65112d 0x113e44b8c35186e 0x225c2278c451125) (w 0x30d66428c6c889f 0x1222227c897089e 0x4d42e888311472 0x226a09ac4b7112e)))))) (q (q (q (q (q (w 0x2f52392c7250bfa 0x30d43924a398b9a 0x61c1f683ef1126 0x225c4258135111e) (w 0x14e424d4135889e 0x61e2bb835906aa 0x2f5224dc54b0bc1 0xffc44b85e10a92)) (q (w 0x113c09a841d1126 0x14ec6314725902a 0x226c2f185cd110e 0x107444987250c12) (w 0x4d644b844f026a 0x212c234816110fd 0x11bc43d84750f3a 0x169a09ac897026a))) (q (q (w 0x103451c41618e76 0x320a227c1351106 0x113c62345a78c2a 0x17442d388308e4b) (w 0x1c942f0844f1126 0x1b1c375888a8b4f 0x1b6c3708bd30e3a 0x25842538b6f1136)) (q (w 0x11cc43d88150a96 0x224c236887f18d2 0x169c09a8883089e 0x11e42f045a79096) (w 0x1c9603d80a28dd7 0x2a9409c488f8842 0x218c30a834e92c3 0x32409e819d035e)))) (q (q (q (w 0x1de415686e50cc6 0x1b8436383a3081e 0x1e742e7887b1662 0x220c1aa83530b4e) (w 0x20542278893026a 0x7a411a413598da 0xab42e88831134a 0x4d402b80610ef2)) (q (w 0x21ec59886e50c7e 0x1e7440a854b0b9e 0x212c22788930b4e 0x113e5db86e8826b) (w 0x8c22d3c39108b1 0x4d444b4779842e 0x212e263845c826b 0x225a51cc2150461))) (q (q (w 0x44c5fa4b318b9a 0x2fd60e5814a96df 0x2f5261ac21505b5 0x25c261bcb31081a) (w 0x25c644d80f30402 0x1472620c6db1881 0x1c74505844b12e2 0xd5c1aa8c41122e)) (q (w 0x25c629b813506b2 0x185430386291135 0x21ec1aa85e10ba2 0x18a644585410b9e) (w 0x18a462a8bd31135 0x222c2a085cf10f6 0x30dc449889712e2 0xb62314cb31110e))))) (q (q (q (q (w 0x4bc1c84887822e 0x117422f83f315f2 0x225c09a846d022e 0x45c16d862910fe) (w 0x18a6314887f026a 0x21fe1a983570871 0x226e2998b67188d 0x3340a581cb0f81)) (q (w 0x21fe23a887f0166 0xd540e58c4d02a1 0x33421d497186a6 0x25c221dc35306ae) (w 0xd4421d87c101ba 0x271c43f81130212 0x14cc44d87190d92 0x4d4314888308ea))) (q (q (w 0x21ec2e888311662 0x275464143518b9e 0x220c2e8883106a2 0x52a1a8c8970c52) (w 0x6740a7443b8382 0x1f060e581488c53 0xba243fc4bb0bf9 0x324497415f82be)) (q (w 0x25c649b82ce9137 0x1b5a598c32f1535 0xdd25b3c0d301ba 0xa444d14bd384ee) (w 0x14be2c4852e9347 0x30de18883131355 0x822620c5e3124d 0x311628c851d04d6)))) (q (q (q (w 0x18ca623c5e3178d 0x1c3262ac0bd019e 0x1eb40058011002a 0x59617381648f5b) (w 0x246c07e89370599 0xa411542e7922e 0x5940c94c638062 0x319623b814a82cb)) (q (w 0x1662634c53f0e8d 0x3022140c28107f6 0x103421484a712ae 0x11b423987ef0fd6) (w 0x31b62f181e303c2 0x41c1df806f0fb1 0x31440df81510086 0x202c3f9880318da))) (q (q (w 0xefe30586170c2a 0x1744636c2f50fb9 0xefe05983bf0fc6 0x1132228c42908a1) (w 0x31ee1be89d912da 0x27fa63ec21505ad 0x22143744c7f881a 0x77c1be851c9903)) (q (w 0xc1412b4c8383c6 0x15746258b6284af 0x148c4f04b638fee 0x27861b285008a47) (w 0xd1a4d6c1251359 0x7744f04c4b8c1e 0x17444034c8583c6 0x26464c88448990f)))))))) (q (q (q (q (q (q (q (w 0x17fa527ca4f0891 0x280c2fa4c898b12 0x323648487f69917 0x30c2647c49f14e9) (w 0x320a648c6d10dd2 0x1fdc3fd855d13a2 0x152c2a485451006 0x78c0ee85330fb2)) (q (w 0x178c2538a7493a3 0x178c25385f29907 0x325620784de9927 0x2772638c1bf18e1) (w 0xfd45194c978646 0x1a40a44c998a52 0x150c11941138226 0x173c4034c9b8556))) (q (q (w 0x321c6364c9d8fd6 0x327e23785e098db 0x32740ee85cd1919 0x32862c4821a991b) (w 0x27642f187fb1016 0x295c36d871d12ae 0x7840ef85cd0fee 0x200c64e842903c6)) (q (w 0xc145774c8d991a 0x201c4e88c8c993b 0x31a429f8c9893a3 0xefc3c84c8d842a) (w 0x7740f08ab90582 0x13ba0f0cc870fba 0x150465043bf87da 0x328e23485e09943)))) (q (q (q (w 0x16f40ce83ff1301 0x1c5c281855b069e 0xd940648a5f0dc2 0x11b43fb87f30f22) (w 0x17843f585cd08d2 0x774155854b0b9e 0x1fbc64387dd03c6 0x31b43f1861513a2)) (q (w 0x14ec64241dd8fb2 0x173c3f581dd1006 0x1a5438b85cd0fee 0x173c0f087ea83c7) (w 0x2ae43ee41e183c6 0x78c2e787eb190e 0x2bec18e880a8a07 0xd3c1a482851346))) (q (q (w 0x1fec17f87b50392 0x1ffc0ed81df0a8a 0x17343fb8c870fba 0x1f8c0ee880303c2) (w 0x1e420edc7d918da 0x173c3f581db1572 0x76e0f18c870fba 0x202c2f1853b16c5)) (q (w 0x17842e6860b0fee 0x1fbc281879108da 0x76c0ee880313a2 0x76c17a87e283b7) (w 0x5420edcc870fba 0x76c40341dd80de 0x16f41f7859c83b7 0x15c50441df8b6a))))) (q (q (q (q (w 0x11042e9831683c3 0x2ad453a41e382f6 0xc761a8879c862f 0x13ca1a8c3590d79) (w 0xf5c2b8435986b2 0x140e29a8b5689e7 0x300a2b8c00d17fd 0xa4463c46958c1e)) (q (w 0x1e460d188328d7b 0xf8a362c53b0d89 0x129c5f743e3895a 0xf8e20183e28f3b) (w 0x2d60ed80bf0169 0x227205fc1231091 0x17f23dac71f0dd2 0xd4225fc593097e))) (q (q (w 0x9bc170867d15fe 0x17b448185f304a2 0x1b4434687690d5a 0x24143748a271246) (w 0x4d415b80ff014e 0x29e0ed8429058a 0x94413782e10cf9 0x1ab42f689030be6)) (q (w 0x1ba451389230ed2 0x188c1bf81010896 0xb1409a864d0c9e 0xb845cf464f83b6) (w 0x1ab42f6890304a2 0x1ba451389230ed2 0x94433e47d983b6 0x1d8c3a88b810bda)))) (q (q (q (w 0xb8418986d112ae 0x1b2a3eec1db058e 0xaf41d580d102d2 0x1da449186d10d5a) (w 0xd643ee85f70ec6 0x1f64223837906fa 0x3f4538862f0c66 0x193c16281350202)) (q (w 0x5a40aa464f83b6 0x15ac2be867f0906 0xb84189862d0e52 0x17b448185f304a2) (w 0x248c3b486670d5a 0x1ba451389f50fb2 0x4d4053864f120a 0xd9c1b28429058a))) (q (q (w 0x255a053c1db06c2 0x3fc163863306b2 0x1124481837f06fa 0x4d448b893f088e) (w 0x10da0b4c1db058a 0xd9c0b486db014e 0x1612053c42906ca 0x1a0c39983590aba)) (q (w 0xb8418982510b96 0x17b41bc837d058e 0x112448185f31702 0x245c49f875b088e) (w 0x29c21a86db138e 0xb02053c1db0852 0x2b6c21a416983da 0x120e2148365058f)))))) (q (q (q (q (q (w 0x25c2327c6dd13b1 0x112a365c91b122e 0x1b761be843101ee 0x1c6e160871b0a01) (w 0x2afa3ecc5490459 0x284c28d47dd81fa 0x98e13282630fc7 0x13c43f5c37d0a31)) (q (w 0x1fce4698b868fdf 0x1c023fbc0f70891 0x1f0e2ae8a3d0f86 0x1fee006800501e1) (w 0x12c633d86fb0961 0x13f237dc37d0895 0x1ffe2e283630abe 0x200e07f82b7059d))) (q (q (w 0x248c4bb8a790869 0x188c32680d0900f 0x38c5fd40d183b6 0x42c06a814a8c9b) (w 0x20ce0798c7a9017 0x227623881d702a1 0x25c626884c90e85 0x1cf24e8c55d17cd)) (q (w 0x1e1c008800b002a 0xefe1df84e88f0f 0x257626c895d1209 0x3f407f810101a1) (w 0x107424984ea9413 0x98413585a89427 0x2ae61948aee94f3 0xb34165803d0209)))) (q (q (q (w 0x12ac25689aa8597 0x10640054afb83b6 0x76c5664b57883e 0x2bfe0ed8afe959b) (w 0xa311c1db0c45 0x76c313400383b6 0x1f9e0ed87e68c4f 0x29c2319c1db0c65)) (q (w 0x76c3174a7183b6 0x1a060ed86808c5f 0x19f2341c1db0d05 0x76c316467d83b6) (w 0x192e0ed864a8c5b 0x26aa3aac1db0ea9 0x76c15c49ab83b6 0x8e60ed82388573))) (q (q (w 0x2f62446c1db1119 0x76c60c4b6383b6 0x2e7e0ed8c36970f 0x16f20edc1db18a9) (w 0x119c45e4bd987fe 0x11cc3d14bef8f62 0x22625f7cbef08ca 0x15244674bfb81a6)) (q (w 0x11b43d04c038a8a 0x37444c4c19913e 0x19dc1054c3781a6 0x18bc3404c558c5e) (w 0x2fbe5f78c1898db 0x23c260cc0710455 0x188c3214c79881a 0x31ee038814e8c87))))) (q (q (q (q (w 0x19d41044c85838e 0x32143c542098cfa 0x16a2643c7d50f62 0x443874ca5881a) (w 0x329e46380150016 0x2852654c6330755 0x8142c183131916 0x32ae08e845c9917)) (q (w 0x8b2656c5671355 0x1f12657c2330056 0x32ce0648cb18182 0x40a57ecafd09f9) (w 0x85c5e841038c4e 0x34605280d097a3 0x32d625284a10d9d 0x209265bc3611951))) (q (q (w 0x3f41664cb98a8a 0xc8442d4cbb8566 0xc1437286a51976 0x32fe2e688d2997b) (w 0x32465e843906ca 0xee41d984750f5a 0x302a3d6c429077a 0x22e265ec5591972)) (q (w 0x32f446384690f5a 0x1eb42e788a88f5b 0x17823d6c5d11082 0x1eb61a187ad1972) (w 0x32f647382ab1049 0x149a660c32911dd 0x330e2ac852900a6 0x29a3d6c7ad11d5)))) (q (q (q (w 0x295a053c5e3094e 0x178c4984cc592ee 0x275e2bb89d6998f 0x237418282851982) (w 0x32f2660ccbd0f5a 0x1eb446e8cc10a6a 0x147a3d6c8eb197e 0x15944d54ba19742)) (q (w 0x17fe30585fe997b 0x227265fc10b0295 0x17fc475489d81ca 0x28ba3d6c5590f5a) (w 0xdf41d04cc18bc6 0x173466087f29993 0x10442d487371246 0xef41dc83b30a72))) (q (q (w 0x1e1c14288eb0aee 0xecc1de83b90552 0x23bc41282ab11ce 0x32e446e43b38f5a) (w 0x185c65143bd8766 0x330c6058a33118e 0xee42ac83bd0a4e 0x11321d9c3b311ba)) (q (w 0xcc1b943bd81fa 0xece1d988ea8067 0x5221a8c3510da1 0x3fc224478781ba) (w 0x2c160278b048f5b 0x330e2e882f51081 0x2822665c117029d 0xce2504c4350046))))))) (q (q (q (q (q (q (w 0x113219cc051009a 0x28ca666c4a71886 0x330c4754ccf88d2 0x7ba1d9c3b310e6) (w 0x4440a440218042 0x334e2ac887e99a3 0x26aa661ccc310e5 0xb40bb4cd584de)) (q (w 0x14d44eb4cd782f2 0x169e0be85a693af 0xd0266cc2f91355 0xcd45774cdb835e) (w 0xc3416e885a99bb 0x48c23042dd860a 0xa6e029829a90b7 0x26aa66fc0530721))) (q (q (w 0xbd44394ce18af6 0x33960798abe99c7 0x210417f8a550fa1 0x1f4666183b30ba2) (w 0x14d4661c40d128d 0x178c2e688d30aba 0x231c60588dd0aee 0x185447385590c2e)) (q (w 0x15663e8860b11de 0x310c49b87490bf1 0x1f4625380fd061a 0x1744420855919c5) (w 0x21065da87008ab3 0x338e622862f0ced 0x333449b85171409 0xc343e884a71886)))) (q (q (q (w 0x32e42ac47d181fa 0x234c2a48824940b 0x239c2a588249973 0x10345f34ccd8ab2) (w 0x210426c4ce78aba 0x127c666840d06ca 0x15642ec85331762 0x3332420c5cf1152)) (q (w 0x281446e884119ce 0x23ba420c5590a66 0x10a41be87b50a06 0x331c4774bb189e2) (w 0xc145d888b919a6 0x1c4449f871d121e 0x13c42ae836509fa 0x2ec41d983469763))) (q (q (w 0x22a450288dd199a 0x210446386170b9e 0x156465c85590a66 0x23dc2e287ea8767) (w 0x324c3b289f50e42 0x129c26c4841894e 0x2f825d8c40d140b 0x1c1c1dc8bc3093e)) (q (w 0x22a41b284fd0e32 0x152c473855d0b9e 0x151446e84f10a66 0xee62ac854911a6) (w 0x334c45c84290f69 0x13f448783b9118e 0x14cc2e788a906ca 0x15742a288dd09e2))))) (q (q (q (q (w 0x152c473854911a6 0xcf449843b98ab2 0x1c8c39a87670b4a 0x178c2bb855d0e3a) (w 0x331c1b28aac8f6b 0x8042e782dd1152 0x1ed43f78b2f1172 0x15741dc88ef0aee)) (q (w 0x239c1d988730a66 0x152446984f10a96 0xb762ac854511ba 0xece27e8a910741) (w 0x156441285d905b9 0x24d449b874885bb 0xc3407e89990773 0x17b45348a568ab3))) (q (q (w 0x1d264fc8a748bb3 0x1d942e287210fd5 0xdf42bb8a750e92 0x1fae02683908e93) (w 0xd32412c3650871 0x129c1de48738642 0x22a607a8136877b 0x22e62808bdd09f9)) (q (w 0x231e25485810be5 0x234e25e846309cd 0x2e5246ec5691835 0x18b439448e786ca) (w 0x105633c841491df 0x2e3233cc1191389 0x9ac34149358612 0x27162188a70926f)))) (q (q (q (w 0x3de07b80fb0c65 0x29d24fcc0511465 0x30d41c84a918bc6 0x16a412585a2955b) (w 0x2f0e32586728497 0x2f761ed83df0741 0x1a025e1cbc30415 0x24c2184c30f0612)) (q (w 0x10a44034a239446 0x32e606f8c649837 0x29d4666c5bf0a35 0x1bc3c34cd38aee) (w 0xb2c00186548f0f 0x195612885aa8007 0x7c24b9c36512e5 0x80450a4ce786ca))) (q (q (w 0x33ae0678a7099d3 0x10d216ec2dd11d5 0x10a441248eb86d6 0x18cc47383aa99db) (w 0x12342498b5899df 0x33ce100852c99e3 0x17d267ac5a311c9 0xe5409c4cf7861a)) (q (w 0x5640c843958896 0xe561ca843899f3 0xdfc3194cfb8852 0x25d44234cfd8756) (w 0x178c60d83aa99ff 0x32a2680c4ab095a 0x26f2654c36706f2 0x14b2599ccd31666)))))) (q (q (q (q (q (w 0x79c12242198432 0xb6416d8319063e 0x154c4ab4d0385ba 0x179c1d54d058aaa) (w 0x342604380549a0f 0x342e2f482e10bed 0x32a2686c04b0439 0x1802654c36106fe)) (q (w 0x3fc59d46018646 0x242e16e890a9677 0x252a122c2dd0489 0xb74523494b85ba) (w 0x254616e8950948f 0xa62196c2dd0659 0xb7439c429985ba 0x2d0616e8b408e73))) (q (q (w 0x1e7a005c2dd0015 0xb74525479f85ba 0xa5e16e82969497 0x52008c2dd0021) (w 0xb7434a401585ba 0x2e6e16e8b9a8d2b 0x268a611c2dd1845 0xb745ab49a385ba)) (q (w 0xb7616e8c7096af 0x31c618e80a50205 0x343e0df81c50f49 0x34460e481d70f91) (w 0x2722689c00b0e61 0x47c16a4d15821e 0x346618586809a2f 0x1a9a1ccc3990b55)))) (q (q (q (w 0xc4c57d46a78c5a 0x21d40dc87d29a37 0x70c0dc876c9a3b 0x18441a44b5396a6) (w 0x150c2974d1f8652 0x34861bb844a8a5f 0x18641558b491681 0xa7448583489683)) (q (w 0x254c37d4d23869e 0x6e40e287c89a4b 0x34a61558b749a4f 0xca45b48a9b1345) (w 0x446894b698372 0x1a410f4d13802a 0x34b64d183449a57 0x30843e54d2f9296))) (q (q (w 0x2c00a86cc9a63 0xd2418c89a29a67 0xcdc1224d35869e 0x2440b281989a6f) (w 0x3243cc4091821a 0x2de46224165905a 0x1e94064883896f3 0x4041bf844a988b)) (q (w 0x34ee27885009a73 0x210a5f2c33717c9 0x1e5a69ec7af0192 0x34fe532878f019a) (w 0x350641d80c90f4d 0x350e0da81c10f91 0x35160da81bd0ed9 0x351e3de8c310f1d))))) (q (q (q (q (w 0x352630881d11a45 0xeca6a5c55d0a09 0xcb26a6c37d09e2 0x22c04d432d87ce) (w 0xddc634874e9a9f 0x34c06e870e9aa3 0xa5415082449aa7 0x35560ac8244852b)) (q (w 0x9126abc6110c01 0x34b26acc3310656 0x283c21c4d2d82b2 0x357614e83449ab7) (w 0x17f26afc0cf18e1 0x6d465c4d6187ea 0x17962f2868c9973 0xb62346c03f18e1))) (q (q (w 0x2626079898912de 0x912638c0111a65 0x99c10543198632 0x200e4018b3b0417) (w 0x4ae253812b09b5 0x18ca59dcd2d02ed 0x34ce05c80c71a72 0x358e0cb80490329)) (q (w 0x358a697c1591a5d 0x5da6b1cd2f1296 0xaa40414d659a5e 0x35940b9834507aa) (w 0x340a1eacd2f1296 0x359616181f3021e 0x252a63ac06918e9 0x359e62c834f053a)))) (q (q (q (w 0x32da18cc31f0631 0x47c387431f86ce 0x31c3194cb78232 0xd4c18f4d698172) (w 0x35b66a886569ad7 0x2cc0668d430291 0x35c630c82989adf 0x35ce6ac85b30489)) (q (w 0x35d6190861913b9 0x35de30c82ab14a9 0x1efa6bcc57f0b49 0x24642234d7b8376) (w 0xd643684d7d86fa 0x192c35583149aff 0x32bc0ff822c9b03 0x361633a86ce9b07))) (q (q (w 0x34d2126c24d03e1 0x270c44c4d878392 0x52423a8d8980de 0x72c089810f0296) (w 0x362e17d87d48227 0x43c21d4d8d88ea 0x20226c7cd8d0877 0x363a6c8c7df0ba2)) (q (w 0x174441c41138226 0x44e0898d939196 0x365608f81191131 0x7cc6cbcd5905b1) (w 0x24042e88d950586 0x61403e81729b33 0x1cc416b8d5900fb 0x27626cdc11f0232)))))))))) (q (q (q (q (w 0x20ec6cec6fb12da 0x368641e8d9f8b9a 0x3cc6cd8201042a 0x21140dd8d910852) (w 0xe9468086c29b37 0x3ec09680f7063e 0x12ac214837d1b42 0x2e44188845095a)) (q (w 0xb6c100883d018e 0x44c3cb8d9b186a 0x2cc6c88d99094e 0x326664c852c9b43) (w 0x166c2944da38a8a 0x145628a85f49b4b 0x369e3ea80c30f61 0x44c6d08d3f0ba2))) (q (q (w 0x129c6c980b3094e 0x211c30486d88227 0x36866c88d99108a 0x226412280af05d1) (w 0x84c161890103e6 0xcb416c82d7041a 0x30ec3bd432d91ea 0x1bea3bdc1cb08ea)) (q (w 0x20f43a7894f12da 0x368c57c852c92db 0x110c4b68da98a8a 0x13c422786fa92db) (w 0x11d40a5444f8aba 0x17441964dab8396 0x21142148d9e9b5b 0x13cc01a4d9f907a)))) (q (q (q (w 0x8546cf40358a0e 0xb5c279c0f30402 0x36b4423833519fe 0x2d1c6d34d9f9b22) (w 0x34fa6d7c5d111ea 0x367c6d78847168e 0x3662089c0b30226 0x36c60598d999b22)) (q (w 0x35f402b8d8d0299 0x43c61a88e106ca 0x35f62ea88d70852 0x6745f9868d1309) (w 0x43c6be8c651196 0x1f546d380c30196 0x10a422184331b62 0x17440598113058a))) (w 0xd1b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51509329287318229683920247373133037572),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,1315079681447600149),(25,116561924366485),(26,594281345004011761899538546821),(62,57732591180710308773789829),(72,549711271537550547573542109319),(83,572010484829167671),(84,130869245464505973024653331),(90,14942159953224739758086),(95,968379483134885942),(104,163423802254450953630540414980),(123,15089828501747556081668),(129,19949268380100378662846468),(137,30409518393277691630060066132539637781),(149,106390158035979083888910357),(151,1121523314164293729),(154,1491011),(175,12752216211),(176,15680241429891399680048),(177,136904097587353),(178,6715425574331791884309),(180,11363649242107861958661),(190,122060287959175),(195,572019281995890755),(237,15089819494550180372486),(238,7969754636150751002757),(239,633902075796053850299794063534),(240,1261096415543894036),(241,8117540287060441800852),(247,1315079681447600132),(248,1315106069726666756),(252,125906229469332),(255,1026919682631049348),(260,32038674285319895036256262),(261,1324114369768120326),(268,1044962120432017543),(269,1148554810150944999),(270,1035923583082487942),(271,1035927981531652230),(284,4649056923323908603948),(290,102266259734690),(293,13577312605488242360365),(294,160535408844804),(299,12282175551),(305,886458763716739078921877053478),(308,1396146124410445839),(310,8191061518541202309262),(313,128452426897000134244352014),(317,999899734335553686),(320,131957436235919),(330,1085469776657326242),(331,869296994543485073),(332,9445818439364641046688),(333,118761685573767),(339,1153061708514181295),(348,262462330902642123870004674578),(355,3837305618385259233288),(357,767606847874518221259964350482),(361,19647332212727234408218646),(366,869291496649801881),(369,1396146124343336982),(371,15237433991081979469849),(388,14905541226988472623148),(395,13245334269153927553118),(396,869299743725289634),(398,548888),(399,262470492295739758674184388614),(406,614073574520278537725570875518),(409,38387564200834382403084296),(412,628940642682630724100044357767),(415,4685909891720541683777),(424,126045163959114853190877234),(428,224307217989731),(429,125358017388676),(430,896305396087570564),(439,11953940565911115702276),(441,116561924366468),(442,1144046262788145326),(449,12618036870511105556559),(451,999917878962151559),(454,126458200178887),(455,68010194893611054185111712),(456,126457663250566),(458,6937425968303602832920809016836116),(460,111225344855152481557413897),(461,107598382910851809831845897),(469,15053020595190753755202),(471,923326993851793540),(473,32644834507279763107266628),(474,932334193106534532),(476,115759333124481663594061846),(477,986377388634980484),(478,103367843486942513972305945),(479,9445746396616225054880),(483,15680218895398507937804),(490,477896845210129383190504308868),(494,38387158345452511361024053),(497,1860056472676393039),(499,99517413531796),(500,12654961887705280823366),(510,1085494518219399313),(517,123314603042287727034376258),(522,2271892347914856037619194541916176),(541,1013428675696337044),(551,279805884750290113066535780374),(552,3800484190580992409622),(553,1914087020935282696),(577,3837377678728411873288),(579,12987079838376353341469),(588,123160135106716),(589,1153058409979510953),(590,4501491996077509025817),(600,311992929976338370547801489474),(607,1153061707843379407),(617,16711483476),(626,11437553318590417379350),(633,453140462276083519996507627572),(635,990879889489035411),(637,572019281861812311),(641,13208440776058035019846),(650,115457101795687594442866727),(657,8597155634077945364633),(663,9408924972108949561510),(683,130307430383788),(684,4685896380920317272089),(693,13429734148748914294828),(696,1035946675980648595),(697,1144045712428294318),(706,13503521126143398363182),(707,14462814868921438027822),(712,6493974569610130817159),(716,1080995317645164718),(717,1144046262788087982),(718,1144045712428351662),(723,1035949974583173326),(729,8191210155471317213334),(732,9445818464103182475345),(741,1927607717301207090),(748,549498534945792082),(754,1878052727767580698),(767,1148554810150625470),(768,1153061707239137463),(769,1153061706366836926),(784,77078171625947843949756606),(785,1751936540138848260),(786,8191210140627708854419),(787,1769950938648330244),(788,972861642218995745),(789,3837359660480470450184),(790,1751958533056086060),(791,1823994134176776196),(792,3318039),(793,1842008532686258180),(794,105563317248024),(795,1585329197751148561),(796,62870636653085369849487502),(797,12101573074642400837702),(798,12886376616),(799,3547445),(800,136904231616608),(801,1193490186344906756),(802,3318029),(804,3481873),(805,1769972931565568044),(806,7969808679346279424133),(807,1535784104560877606),(808,3186967),(810,13577312602188096602157),(811,1026919676791791668),(814,3449113),(816,3514649),(817,3547417),(818,3219739),(819,3318043),(820,3318049),(822,3252517),(824,3350821),(826,3252519),(828,117110270566547),(829,14499618272979467206722),(830,1783483730447679532),(831,14942340130748496445506),(832,1819512527466643500),(833,1842030525603495980),(834,15237560095721782919194),(838,30409761938173985195014268778204004373),(840,2531609),(841,3136306818988283953160),(842,1148550409083961504),(844,12080873537),(845,990912325283455124),(847,3449143),(850,3547447),(851,32038895664266476729499676),(854,3113067),(855,80273342496875),(861,3547457),(862,77379812613877415105822880),(866,4169419061608480645128),(867,3481929),(868,3514697),(869,15237433991081509568534),(870,92368775725188),(871,14610298737421724516418),(872,1878068121400131634),(873,1945622115810689074),(874,1026900988382969956),(875,954843394345042004),(876,140754602934455),(878,1540287703248216083),(879,549498533872025620),(881,279805884676431076427940790292),(883,127558852092039),(885,77380439978843247753199768),(887,188572754493520),(889,864771401797632064),(890,1143994578694602878),(891,1080944183911415920),(892,963850593599782998),(893,1540287703248683030),(894,819735405523927094),(899,3514721),(900,1035908187637710950),(902,684627416702812184),(903,1008886589873487968),(905,15385071003414905397316),(906,3449189),(907,3481957),(909,257522057164172478927826354196),(910,3383655),(912,3449191),(913,3481959),(914,62871706577752443885592712),(917,2271899778577775274351287710793772),(919,7674638256168252850309),(920,810728206269186100),(924,140750441693329),(925,3481969),(926,657604719426961424),(928,106115624206369),(929,136354073264332),(930,1116993323170717828),(931,1044962120432017577),(932,38387896287282400838008919),(933,423386199433068564),(934,1544804499364626494),(935,1035926876180766772),(937,186926976639058),(938,119998505593084561080893444),(943,3137877),(944,8855473082259450224692),(951,1144039658134085701),(956,8560329674634894049415),(957,5050877119641942193117049314795572),(963,6235720159176139391109),(968,3579051200253008257049),(974,38387564200849228427837502),(975,9445602261083559821457),(982,12617996332616565317651),(986,108505778292371630066540609),(992,8301741982433502462088),(993,4169432590551452254240),(1000,314473646016451012195346997273),(1004,9187509969790390550692),(1006,3800421139084684238868),(1009,886458763938104537795170590758),(1011,262468981064678267941168398340),(1013,126457663250575),(1015,13208364209916567396439),(1017,1026940575633997924),(1019,12617996332616565071891),(1021,954862087519248519),(1023,13134590744420476936269),(1025,93702598165064096694820870),(1027,1878068120527716429),(1029,7969961813278951940243),(1035,1531279404347662361),(1042,1531279404348096532),(1049,5571380636553549897766),(1056,4685968447862754517079),(1061,120411020517526),(1062,3136252754899148914708),(1069,122060220711095),(1074,3136252754899148898312),(1081,1153027619761291424),(1086,3579051193653321211912),(1087,1153061708313141463),(1088,107606942546880832981344324),(1090,15385399766187703443524),(1091,118210252169369),(1092,14429962423),(1094,14647012062339038109700),(1095,72845344589573134576918664),(1096,106114684551231),(1098,1720444883154198590),(1100,136349240836228),(1101,84628017489329076144701465),(1102,8301994206003068993669),(1108,10330424396850718212115),(1116,881501563393400308432514744324),(1123,14093884496543895789647),(1129,8302025743299115614368),(1134,18112881628078557490001839648753885188),(1139,186923755462741),(1141,1531279404348096589),(1143,1643872141999194156),(1147,1540287703718486098),(1148,2892057),(1149,29319919496375722414645270),(1150,99517413433477),(1151,99517144924293),(1152,99517144998021),(1153,210015244501054),(1154,1540282755446382614),(1155,1711554782625964100),(1156,62129185660964),(1157,1148524020670759074),(1158,38386973864499874327953428),(1159,3416421),(1160,279807698323500494243930701892),(1161,28412966809682178847457288),(1162,1148536666665377990),(1163,3383639),(1164,1544791851490902024),(1165,3383607),(1166,2547993),(1167,18740379584583234373206036),(1168,25691961310803128658108438),(1169,3416445),(1170,549498534677430352),(1171,549498534677430304),(1172,4501460470880117825568),(1173,7121298989301028356233),(1174,131401304367238),(1175,10330568524683647590420),(1176,14093884496544566927422),(1177,1396183508611162134),(1178,1720444884026400827),(1179,15089936610131060293671),(1180,1396149973036736534),(1181,186922815889428),(1182,9187528000683587739782),(1183,3383679),(1184,9445818464106941358256),(1185,9482770505089715929152),(1186,4685981960860726853680),(1187,4501514521223411597392),(1188,1013428673683046536),(1189,106115691282594),(1190,972883632652992648),(1191,13208364209916567396422),(1192,1153054008711332000),(1193,2810197),(1194,136350247157824),(1195,1860053722890649650),(1196,1535794549719973938),(1197,12950091770787864870978),(1198,3579091736499086557206),(1199,3137889),(1200,1535741218305245192),(1201,93696436884977388666396697),(1202,1855536379099480096),(1203,7969682573058013659200),(1204,140754602934465),(1205,140754602877121),(1206,2776691893820706751489418727957999300624416790),(1207,106115690905654),(1208,140204377366732),(1209,13134550210373489418276),(1210,17114259606),(1211,3416405),(1212,2892117),(1213,128105990357056),(1214,1878030185027371028),(1215,228704928792608),(1216,3579051200253008281620),(1217,226506643775508),(1218,3579091736498885148704),(1219,176478126473248),(1220,55313005218724215127220247),(1221,210015244632158),(1222,3449173),(1223,15101255833),(1224,115465033918161135642271766),(1225,12282150975),(1226,210015244632126),(1227,14093884496543291547703),(1228,1720444882952658999),(1229,7969682573058013397020),(1230,69823731201487537983512728),(1231,7010469897823791005838),(1232,689132662241525788),(1233,869296994543542434),(1234,11363577185613537116185),(1235,14130714927699797540944),(1236,1116976830227316788),(1237,262470492037476332793191841836),(1238,118209782292615),(1239,136902083248192),(1240,1148550409084076192),(1241,1153061705292841113),(1242,117660629778485),(1243,106115154387079),(1244,59848580340445931772117127),(1245,140202229817497),(1246,14093884491596093440062),(1247,3416373),(1248,2924885),(1249,86321730322579),(1250,14647106653327127003140),(1251,3514709),(1252,12953510038),(1253,7822144650911939199040),(1254,8892375584755768656008),(1255,127554691555464),(1256,4685981958661636661328),(1257,118208037290131),(1258,1121523865665151129),(1259,4685981958111746310192),(1260,1612345298226176038),(1261,8560158544446727987336),(1262,9445818439365110866080),(1263,84122774044758),(1264,13134550210374361849892),(1265,1860016886029533206),(1266,14056905430107817787460),(1267,15348200035464847687728),(1268,13134635782615975370820),(1269,8191327255110284394548),(1270,9482747966750613733440),(1271,116558702215221),(1272,7969714102104837128325),(1273,29319919505397767626555414),(1274,3449175),(1275,3137879),(1276,117661570228375),(1277,3449161),(1278,31435650401713008196976648),(1279,3837359660480604667912),(1280,31435650401713008331194376),(1281,3137847),(1282,1585336894333050960),(1283,118209647976595),(1284,56493954600969034386773374402056871957),(1285,12618144956902162448454),(1286,2793801),(1287,1535784652907266116),(1288,11806488200064608370720),(1289,77380144799411770892746909),(1290,1396149973036736550),(1291,4686022487209387999264),(1292,136901277941812),(1293,1026926273861558336),(1294,5940522681410972680260),(1295,210562987049040),(1296,881516070650823149021578166292),(1297,7748766872050630666602952947974206),(1298,13208364209916567248966),(1299,3514711),(1300,2810167),(1301,1270046982634954773),(1302,11437553318590417379366),(1303,208915397484645),(1304,1531270608053510173),(1305,117661570228358),(1306,272378244514514777173261467656),(1307,1080989267109191734),(1308,8560329682331811217544),(1309,4685909891720541683732),(1310,193521630584864),(1311,1585329197751476249),(1312,136903559659604),(1313,9445818464106941382829),(1314,188572754493472),(1315,77380144857964065150599372),(1316,1531271707766267929),(1317,9445881489758014931089),(1318,9445854489604888641688),(1319,28412966863738020437475350),(1320,28412966809694825110355993),(1321,116561118134325),(1322,140750441808029),(1323,186923755413586),(1324,12101573076290661130248),(1325,9445818464107210014801),(1326,34156213156237183216386080),(1327,186923755413524),(1328,34156139369260888378179616),(1329,193528073035808),(1330,810733700538114069),(1331,136901278072884),(1332,3121493),(1333,139650862661685),(1334,3837359660480604962848),(1335,1531279404347858969),(1336,1787965337157812228),(1337,16711483492),(1338,14093884496544566927454),(1339,1026920776303419446),(1340,13577312602188096593959),(1341,9482747956308877377588),(1342,9445746397716005191837),(1343,990894733097410700),(1344,186926976639044),(1345,810727104274112564),(1346,77682671415708310233940020),(1347,1720506462113882234),(1348,4169419077552741859360),(1349,122060556427421),(1350,140202498285725),(1351,4169401056556021448724),(1352,1720444884228038750),(1353,11363577184513824161817),(1354,2695449),(1355,8707655931444088512657),(1356,31435207625806546081054728),(1357,12752216221),(1358,92368640614409),(1359,3579028655863706583048),(1360,864776896871931929),(1361,1720444882952634419),(1362,2793753),(1363,106115154444448),(1364,1585320401456832537),(1365,26297162157928486757777430),(1366,7600954875310838562950),(1367,1153061708312879287),(1368,1157562006385262718),(1369,228706002673696),(1370,3137895),(1371,3136315805293932101652),(1372,140754602959041),(1373,136903559774294),(1374,106115624206481),(1375,463918596079403028),(1376,1040437078246555702),(1377,1121523316177813670),(1378,1121500771960406068),(1379,1400667318371532822),(1380,4685909891720340357152),(1381,12618144956902162473030),(1382,63473212966840620113051787592276123692),(1383,1540278906014556182),(1384,136903425556564),(1385,1481701871268839432),(1386,10330415389651463372805),(1387,1144031964371361887),(1388,106115624206493),(1389,1535784652907249672),(1390,12282282007),(1391,1013428677844263110),(1392,594278926303732231058777817224),(1393,105563585773621),(1394,139648446742581),(1395,1013430327178879174),(1396,972895730301067411),(1397,9150584978438899556484),(1398,106115154362518),(1399,140754602959038),(1400,102767107247278954608328724),(1401,38387564200843730533793814),(1402,1153045212618424477),(1403,102767107193235759079784468),(1404,13356163207),(1405,2576128491667288936085707345477676),(1406,32644834507279762436161544),(1407,314470321470415540720478142508),(1408,1116998822943662096),(1409,77380144799408473029337248),(1410,972869339471618183),(1411,13171484235866900856880),(1412,12581165904211053658180),(1413,102767107193236858792738836),(1414,9445746394417134698656),(1415,77379554476576516559077533),(1416,3800484194429417726034),(1417,972895727079465095),(1418,972865490711134341),(1419,1153058409979633880),(1420,1121528813870391512),(1421,127558851551271),(1422,572010485298741280),(1423,140200686051494),(1424,12147826821),(1425,8855473099851636269140),(1426,12101573076290526912520),(1427,140750441676863),(1428,127005875159175),(1429,15348186522466875359270),(1430,7674638256168252801159),(1431,13208364209916567396390),(1432,17114292381),(1433,7748766888976957276835357435682910),(1434,140202632265839),(1435,572010485097414688),(1436,72846082459336082153635976),(1437,544751954966887672231130013844),(1438,140200686051478),(1439,6494006103054195196039),(1440,8892344059558377046176),(1441,12752183431),(1442,118761685434439),(1443,17114259609),(1444,1153054008711422112),(1445,1396149973036507155),(1446,14429986999),(1447,136353871831094),(1448,1585336894333083680),(1449,88514981232656),(1450,136354408882380),(1451,1013429776952729733),(1452,981897982156210240),(1453,62870636594536924620849285),(1454,14094708658021262041135),(1455,53199119357155448965939336),(1456,53199119357155448965890183),(1457,3456759802610970293228846808983953707041439748),(1458,3137817),(1459,7822126636516986896468),(1460,5172628539734475694241016144216221),(1461,136353871487108),(1462,1720444884831576111),(1463,972878135094837383),(1464,1153061705292841117),(1465,1878058225996832845),(1466,1148550409084076189),(1467,1004420927289540672),(1468,886453928013460644046087569431),(1469,1396170314471628822),(1470,77380661380308928101482672),(1471,13134568226422474448964),(1472,210015244607582),(1473,13208337187768912502791),(1474,12101532540045589946385),(1475,56826646987983072070380302455355416580),(1476,972895727079120967),(1477,1603340298196131908),(1478,1720444884026376251),(1479,8892262985418631422092),(1480,140203907596481),(1481,981902380337037398),(1482,186923084324932),(1483,9150557956290641444996),(1484,1265568675265019912),(1485,9408924972108614082722),(1486,12101532542244747280389),(1487,2576128490155799620174094440783916),(1488,7261652348774667755357265938145318),(1489,1153061708514517214),(1490,1148554810352263390),(1491,2941239),(1492,122408425186410819356295234),(1493,119688342092277903713206338),(1494,1121514517668503687),(1495,17114521783),(1496,1585336895406874711),(1497,122060220317767),(1498,15385093521413042249796),(1499,15385071003414905503812),(1500,1153054008711315601),(1501,25502253147),(1502,1860020734655774742),(1503,3579091735399373209620),(1504,1860056473280561214),(1505,32040297616812779986280454),(1506,13208945174268498190374),(1507,4686022494356415168544),(1508,106397573658627413702639648),(1509,7221260807318735326679160785829892),(1510,10330541511881976389654),(1511,1603338648727339085),(1512,1044962121572753543),(1513,1144046262788145329),(1514,125351909523523),(1515,229254953082957),(1516,9445818463007429492817),(1517,1148538315999994054),(1518,1477237858758156356),(1519,131407076188294),(1520,193521630584926),(1521,1585320401456799761),(1522,9445881505701805949078),(1523,4685981960860727042128),(1524,1724945734069534770),(1525,92369245626500),(1526,12654975401803033411664),(1527,1121515609998917656),(1528,1261025489527685137),(1529,3579091736498884837398),(1530,8302007697010741919892),(1531,1540298698834763798),(1532,999917878961954969),(1533,9150292209824074612868),(1534,1148554810352271576),(1535,1035946675980648582),(1536,118757524643975),(1537,1121524411662123108),(1538,972865490711117959),(1539,1148550409084076185),(1540,226505905651792),(1541,1121527164670107745),(1542,5903665252851260727429),(1543,100616589467780),(1544,1080995317645303982),(1545,1540287703718486038),(1546,9445881502955711504567),(1547,1121527164602982497),(1548,6494015113553259995281),(1549,1878068120661958733),(1550,12654934865557425012774),(1551,140754602696864),(1552,140754602696861),(1553,869299194170720401),(1554,1148554809076883646),(1555,12101573076290526978065),(1556,1616862093402554430),(1557,267426484283635822124312592404),(1558,13134590746619634556964),(1559,436899197472735254),(1560,12617964804669589348377),(1561,140202162692249),(1562,127005875314838),(1563,1116979029519540358),(1564,10330415389651731947542),(1565,7969754636151019479173),(1566,140204444467393),(1567,10330613566177009647636),(1568,572016532814282784),(1569,103670074941846170930438166),(1570,8264952076524132671509),(1571,572017632325910560),(1572,14093884482798926438455),(1573,1148550409084190896),(1574,1477256001303920708),(1575,1121523316177100897),(1576,972883632652992660),(1577,1153061708313141438),(1578,30830043577577798159613956),(1579,77379554490087314904318097),(1580,140750441922713),(1581,118761685901462),(1582,9187491964736656031892),(1583,1121518367436087446),(1584,761192459732680849),(1585,792726454291046533),(1586,614085967227608350223638904980),(1587,77379554490089513994952861),(1588,1040457421293019305),(1589,13577312605488242237457),(1590,262463237744553761983627837444),(1591,8560081976655523029127),(1592,119860593524904),(1593,15385134050509878386741),(1594,761196308224704647),(1595,9445881507354093682848),(1596,136355548766289),(1597,7969754636150751019153),(1598,127006345191593),(1599,4169432588350617026568),(1600,12655281643278689804356),(1601,14093884491596093464663),(1602,7969754634501483577489),(1603,74961370570737653635022864),(1604,1153061708514517182),(1605,4686022490505305563183),(1606,8523427204028507168902),(1607,14094316844858177626215),(1608,302086991478316147971671343129),(1609,1720444884026662999),(1610,193520556310545),(1611,77380661380287484403196064),(1612,1044962121505620102),(1613,8892371081156141301896),(1614,140754602958911),(1615,1153058409375604949),(1616,140204444623079),(1617,1153058409375604951),(1618,13577312605488242499632),(1619,1008926177124515936),(1620,262470492369558261266127536146),(1621,999917878961954963),(1622,2211045120615058287348242096439340),(1623,1044931881915957381),(1624,7822122094977765023765),(1625,954848886466486293),(1626,119687567288493311217205314),(1627,1008906931979452512),(1628,614085967227608361768779456662),(1629,11437373172956055117849),(1630,2292182188181057955849465059819566),(1631,7969961801733610045587),(1632,208915733028965),(1633,4501514521223411597409),(1634,229254953082962),(1635,1720444884228038718),(1636,12101532543345400348740),(1637,7969961814378463568008),(1638,13208422760010325221414),(1639,9187491977934352736390),(1640,968361891083747464),(1641,945894393560867997995703713830),(1642,2251609936497372893390938420232236),(1643,990879889489084549),(1644,262470492037476332793661702190),(1645,11806353092076257017881),(1646,140754602959031),(1647,126457663250599),(1648,18777597050402363529304283675741339692),(1649,59485062437019034444379789088444694532),(1650,680100174420942868),(1651,10773281382950808887300),(1652,1396207697866973237),(1653,119989023840511190087385094),(1654,1531279404482338836),(1655,56494340006366492162824750225598496772),(1656,8302030241949530955840),(1657,127558852591655),(1658,111230030337156604477898832),(1659,14093884496544365289527),(1660,7010605009111415439502),(1661,846853755896435892686703214612),(1662,2150158273491163044394182490865668),(1663,824257697922662452),(1664,1032565307883558269957058502722),(1665,106115154411670),(1666,227056332455986),(1667,123315119627687931564097602),(1668,7305658333200229924999),(1669,210015244501051),(1670,1035923583082487951),(1671,106113677393944),(1672,869283249036984348),(1673,981897982156111924),(1674,12953510041),(1675,104465886920839),(1676,122105418783589787358388268),(1677,21103644603738430964414117323737587756),(1678,1080952428771672092),(1679,140202833617056),(1680,1540340479806816278),(1681,9445881489758484709536),(1682,1535784103621312534),(1683,106113677393948),(1684,1148550409084018845),(1685,69519950026403262925840521),(1686,58337681320351275515355291),(1687,58337017237564621971497115),(1688,9445881509001548300316),(1689,8296352305177677295944628969873429),(1690,9445602261084029599904),(1691,1148522920823586978),(1692,1540278906819895303),(1693,13134550211474074664996),(1694,8855247886883912065045),(1695,810733705034899477),(1696,8412526029114077519893),(1697,88520954478620),(1698,88520953921552),(1699,846805998752061319633449828380),(1700,9408852893622244491421),(1701,13134590744420476813348),(1702,32644834516288612099293252),(1703,6494042131851214160008),(1704,69217755492009345446109236),(1705,8264848494286016135264),(1706,783720904035377307),(1707,1148541614937350327),(1708,105015642783906),(1709,31435207625812043773804564),(1710,869299193298362528),(1711,25691666153874806527926278),(1712,1153061707239252167),(1713,549703714459946406677182652551),(1714,7121267470700840689812),(1715,9445602253386978427033),(1716,15089819494548301324294),(1717,32039855016569794759639046),(1718,453140462275723195741360398388),(1719,46246947236024010383204373),(1720,8892344059559316570272),(1721,549700692219197857197966205078),(1722,8892344059559316627616),(1723,1085491218207809693),(1724,111225861386506744799559727),(1725,1013415480079679516),(1727,126045569787484474801012786),(1728,32038895686787773938122796),(1729,70126110063690805182537894),(1730,10884056434532395089986),(1731,77378373722800370482389145),(1732,614069342394394106793689161862),(1733,16644276289),(1735,8301859077673282863169),(1736,1335348),(1737,15033172020),(1738,136351724003460),(1739,100616857993366),(1740,6752323575429519802420),(1741,37388249508117724232680537021917863988),(1742,3800484190580791099414),(1743,453137137287272139860432560180),(1744,557140119813679261260119523380),(1745,9187518997880366219398),(1746,76775645027646453677670566),(1747,1116978479696093205),(1748,9187518997881305768102),(1749,9187491944945446731924),(1750,55315034729921375605260414),(1751,6752323568280613330965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35441bc8cef1075 0x27d4482844701f6 0x1d8c3b289771836 0x2e406389931206) (w 0x178c6cd8dab0f2e 0x20c408980b30852 0xcfa07dc68d108a 0x15143a34cef8e9e)) (q (w 0x33be19f837719de 0x6c45008d6d13f9 0x31840a4877300ae 0x4ac48249fd836a) (w 0x20e2095ca270e0e 0x1a3442280fb19de 0x34fc0598d8e81f7 0x25dc6b6843499df))) (q (q (w 0x121c0d487011592 0x3ec3dd8cef1072 0x36ba07dc4290d1a 0x3682243c0b31b5a) (w 0x1a3642380b30986 0x2b2641e8ca11085 0x43c6308a8313f9 0x27f634688390166)) (q (w 0x245c48280f319fd 0x1e5c0d784db0dfe 0x121c346883913fa 0x1a646c8811301f6) (w 0x3ee6c880fb090e 0x340a089cd651b4d 0xb0c48081f31b2a 0x295c5348a2e890f)))) (q (q (q (w 0x44a4fec8f10d1b 0x17440598877090e 0x6e430b8d348227 0x33be2538839090f) (w 0x29ea3bdc77b18b9 0x20f4182834f0f3a 0x340c61a82d9053a 0x7243bd8839021e)) (q (w 0x944353477b8852 0x17b4170826f0f3b 0x29ee2f189031316 0x20e4095875b0ed2) (w 0x33bc3bd8797090e 0x1dee41780b302ce 0x20bc3bd8d151a7d 0x44e6c88113108a))) (q (q (w 0x369c59e88ff0e89 0x2cc47a832d10ee 0x6e469a432d8ba2 0x1dee41788470c16) (w 0x1dec69f810f1679 0xcb44228847105e 0x3ee6c880fb0226 0x22641098d9505b5)) (q (w 0x362c6cc80d901d2 0xd9403086c48227 0x1c745e28604865b 0x10dc3a586db093e) (w 0x85447085d511ae 0x3cc19a82d70402 0x2ad428f46c58852 0x44a3bdc577198e))))) (q (q (q (q (w 0x28bc46b41138ba2 0x25545a085d511e2 0x271c253875b1196 0x23d42f184370e96) (w 0x21dc40480f30d8a 0x174443b89c90852 0x1d2a089c0fb0226 0x366c41c86c5894e)) (q (w 0x2f16140819691ff 0x2414374897715ed 0x23fa57bc5cd0852 0x44c07d8d9f01e6) (w 0x368c3b0896c91ff 0xcac0778c63052a 0x2b1441d810f023e 0x1f7c16284430b9a))) (q (q (w 0x10a421980ab01e6 0x3be47f8113108a 0x211416283351589 0x13cc08980ef108e) (w 0x2c2a077c2db0226 0x21142e6883b0c9e 0x85410080fb107a 0x1b62077c11301de)) (q (w 0x25dc5594295893e 0x44c07786988657 0xd1c54385b481df 0x157442182ab0a96) (w 0x1b7c49f855b150a 0x20ec21b85e30db6 0x10a4279c82f0b9a 0x3cc57b464f908a)))) (q (q (q (w 0xc8c61282d9093e 0x3bc417864f108e 0x3be07d8113108a 0x17cc07dcc4f1079) (w 0x240444c411394ea 0x1bea327c107021a 0x18742a188e11902 0x1e2a30ec3650852)) (q (w 0x120c20c86d980c2 0x123424983ff0e86 0x127c30e84e909da 0x193c3d8847b0ab2) (w 0x17bc22184330376 0x49a47fc33b01e6 0xb0c11880ab0086 0x14a42c589f892db))) (q (q (w 0x7a422888e10a5a 0x27e6079844312da 0x34045138d330871 0x10a434e86a312ee) (w 0x2a1e0f48908950b 0x8044fc896d11e2 0x1ec42ac8a8505a2 0xbec3ea864f11fe)) (q (w 0x3cc221813506ca 0x226247fc85f061a 0x1a324b6c107021a 0x2d0447885e30852) (w 0x135447f887712aa 0x5ac53d468d9012 0x289c49187691332 0x1d2c4828bf30dd2)))))) (q (q (q (q (q (w 0xf520b5c429094e 0x8aa1f3c90107ce 0x7a46b1829d009e 0x1c5c4828d4b093e) (w 0x1b6c3708043122e 0x2cc0558439024e 0x10a4480896d07ce 0x23fe07984431012)) (q (w 0x3cc0b5868d1195 0x14a2346c0ef10be 0x36240a4458d8b1a 0x1d0a4ccc0df18ea) (w 0x284c20b89f9891a 0x10e2276c4ed09d2 0x8c4059805712c2 0x245c6904a7b8586))) (q (q (w 0x140447087110a5a 0x10a453d81e908a2 0x13b44fe4a7b86ca 0x171c1008a7b0c3a) (w 0x127c54282cd05a2 0x1ec423d80fd0ab2 0x110c21983651332 0xcec2f185ef0852)) (q (w 0x217c09a81bb061a 0x3f465c87b08c3b 0x10cc30e88cb02d6 0x1a34077885f0886) (w 0x157436f416b9b16 0x7145a089fc8c3b 0x29c465468d9012 0x178c0b588770d1a)))) (q (q (q (w 0x5ae077885f0852 0x1d0a346c60d09d9 0xe624fec419083e 0x8ac09c8c31050a) (w 0x10c33189170e76 0x1b9436d86e1009e 0x2cc0558439024e 0x157448481e90586)) (q (w 0x1ec423d868d11e2 0x10cc0dd84c30c9e 0x23d4221885f0852 0x3132027c36501e6) (w 0x2cc412240ab8d8e 0x5ac077804e8733 0x26660e58998809f 0x66427e830516f5))) (q (q (w 0x1b8404386a50e2e 0x36421c88990dca 0x7a448082c30166 0x157419689090f16) (w 0x6ec261868d11e2 0x110c23d83650852 0x26643d880fd0866 0x202447a8d4910ee)) (q (w 0x10e4552892e8d1b 0x2fb4618492f8852 0x12c41ef83db07ca 0x217c027868c8963) (w 0x137a027c16b01de 0x1ec40d7868d979a 0x23c2327c0f30c9e 0x21dc69481b911fe))))) (q (q (q (q (w 0x10a4079844b0c9e 0x221438086e90cb6 0x1a34618464f86ca 0x3252346c0fd035e) (w 0x1a3464388ff8362 0x2e14154878a9333 0xca40dc87b1068a 0x266443b88cb1972)) (q (w 0x1b0c37487010c9e 0x11dc1b288850cb6 0x110c42f84290866 0x30c2327c8cb02ce) (w 0x3644e14999983a 0x3bc027864e94f7 0x347a027c16b11ea 0x13546c5887712aa))) (q (q (w 0x193e027816b11ea 0x362a552c2051355 0x25b44a64ac5809e 0x1e2c3d880570c9a) (w 0x135c0d381a30906 0xaac6254af7833a 0x2bdc26f840d11e2 0x22143748701120a)) (q (w 0x110c219847706ca 0x2bde3ea83291196 0x226403484771299 0x6fc63280d501c6) (w 0x2bdc07980fd0f62 0x2b1443b84430866 0x5ac47a804f0c9e 0x1d0a027c0ef10be)))) (q (q (q (w 0xcac52b416b8982 0x193e03488988657 0x2b162538c431209 0x2bde2148d2514ad) (w 0x33ea585c1ad0f15 0x25dc3308b31944e 0x22625a0c69d0d46 0x2dee63a814900de)) (q (w 0x235a5b0c06716c1 0xc7a027c04f0baa 0x41c37e4bcd81fe 0x1a4086894897db) (w 0x312e30985e0983b 0x27a45174c4d8a96 0x271c38b875b13d3 0x313e52b855d0dc2))) (q (q (w 0x13a631c0df0585 0x6a4195404f8ba2 0xe842508bcc8657 0xdf447b83830df6) (w 0x1cfa1c1c4291a72 0x271c52b473f8d76 0x13c45e6c5010e32 0x3242640c3650852)) (q (w 0x1b42643c7af0bc6 0x321c281871f0bc6 0x8041184c8789e2 0x325664e82cc9923) (w 0x215c64ec5771081 0x353265cc85310ba 0x28dc42e8857081a 0x296a53bca7710a6))))))) (q (q (q (q (q (q (w 0xdf43f783a10aea 0x33be5b68d7894b7 0x24be06181a1125d 0x17a415a8be91719) (w 0x2d8614f8b608bd3 0x2fa6437860b11c5 0x1dca65ec5631979 0x2cc208815103aa)) (q (w 0x2bf461583b300ae 0x10a441e874f09e2 0x211423a86571076 0x31d4083873083ab) (w 0x33fe23a8c3b1b56 0x1cc40f480690ef1 0x33fc05980d30dc6 0xbec3dd8d431876))) (q (q (w 0x7542a289d5105e 0x11d462688430aba 0x20ec42284291072 0x10341c141d58cae) (w 0x152c2a28843107a 0x32944214779908a 0x87c6058ca10aea 0x8c411a828504ea)) (q (w 0x32044848ac899ff 0x276441e4909908a 0x8c467f8201042e 0x1c454184829903) (w 0x7a46404cff80ae 0x29c42388451212 0x1b1c3bc873b0e3a 0x295c36d89170dc2)))) (q (q (q (w 0x3bc09a882d0852 0x754027879719fe 0x756027883b0f2e 0x1514421844f1079) (w 0x2a14168444f8a96 0x1de607e830d0ab2 0x242614e894b0691 0x1de44178617038a)) (q (w 0x1f7c11882350402 0x8cc13b8338950b 0x6ec6d1852d0a52 0x15643dd8201093e) (w 0x110c19d892f0ef2 0x9de4168847026a 0x7fa19cc1c5069d 0x94e1298da3000a))) (q (q (w 0x20bc30b83390442 0x7a4228883d04ee 0x20ec09a8443150a 0x20b442380fd0cae) (w 0x9de57b883c8443 0x80413b86e71b45 0x113c09a84430ef2 0x2114077882d01fa)) (q (w 0x246437d42778852 0x13ca3bcc83d0e9e 0x88c52a44f394ca 0x1de427986e71b46) (w 0x15c13b882f0c2e 0x113c22188470442 0x3bc41681d501fa 0x13c422883b0cae))))) (q (q (q (q (w 0x7a464842218852 0x10a42288d9d0447 0x1b2c47384b084ef 0x1cdc39a897716e6) (w 0x11462ae80fd0852 0x16941428a870469 0x12c62ae820108a2 0x94e11882530465)) (q (w 0x3f422781350961 0x10a442280ef105a 0x210c2ba8253009e 0x9dc41e8ca10436) (w 0x75407e844f0886 0x20ec32b80ef105a 0x20e411085ef0852 0x5213bc04f108a))) (q (q (w 0x31dc258c48d0926 0x73c03683ff0e62 0x11443dd87730b46 0x20b409a892f065a) (w 0x20e430485ef01de 0x11462ae804f108a 0x8042288ab9105d 0x12fc42185751b46)) (q (w 0x1de4650821b0dce 0x884304827700ae 0x75407e844f0886 0x20ec32b80ef105a) (w 0x13c41c8429108a 0x1c04346882e8437 0x25dc3058663122e 0x211c2f086e50db6)))) (q (q (q (w 0x1354053847914ae 0x4a407e844f0436 0x10cc41d865703aa 0x20b442284290886) (w 0x21142e6804f01de 0x2c2421a404f809e 0x75639f834081df 0x258210dc49f1879)) (q (w 0x17d2110c439003a 0x80c5de427784d6 0x11461b28c4e889f 0x10a452b89531a71) (w 0x13ce3ad85ec897f 0x10d407789c70b7e 0x10e21b5c56706d6 0xd02346c139003e))) (q (q (w 0x2e6409d47358512 0x1de623a8c4c8e7f 0x3ba48cc1d11a69 0xd942788a5b0ab6) (w 0x1b8436386db0e3a 0x27e2497c42914ae 0x67c55b49538926 0x3be1b280ee833f)) (q (w 0x53a4b0c2f5009d 0x16c09c49f992da 0x2a1e2ba852a950b 0xeaa584c37d0a05) (w 0x42436a4b7381ee 0x72c61d8dab180a 0x3346a087cb08ea 0x368a084c2bb0166)))))) (q (q (q (q (q (w 0x8546d44b99823e 0x3f45a08cba977b 0x6641408604980b 0x2dec27184f68503) (w 0x1ec45bdc1bb0296 0x33ea640c0b30192 0x1a5c48b8661138e 0x8546d14c918d1e)) (q (w 0x33fe32d813899f7 0x18ea5f6c10d17d9 0x30a4597463b8d86 0x2c462148b109853) (w 0xd94206837d1ab5 0x15c6b74d018852 0x34860da87869a3f 0x1b8448b86c70705))) (q (q (w 0x350c61d43838db6 0x2fec5bd4d258f92 0x1f540eb8787136e 0x232c43b810f05fe) (w 0x34c3df49b7809e 0x1a45fdc2ff0de6 0x7044a4843b162a 0x1f224a4c61708ea)) (q (w 0x35746cb4d2985fe 0x350619081bf1a67 0x43c4a4886b0fea 0x17d24a4c04f136e) (w 0x306c3b482fd173e 0x1ba451384ad0956 0x10a42bb86fb0e92 0x6140bb49b78bc6)))) (q (q (q (w 0x37461d84e31676 0x202402782ff0faa 0x2cee465896d03ae 0x24fc28f82c90be9) (w 0xc7c21c86db0e3a 0x26dc25684ab01fe 0x10a42bb874906fa 0xa746b142c98bc6)) (q (w 0x235c1b286e29a87 0x8ac63781e90a7e 0xb2447082171a86 0xdc034894d09c2) (w 0x32045bd80d31132 0x2cec17f87d50f0e 0x18440eb88f111ea 0x232c43b885f0c32))) (q (q (w 0xc7402784291012 0x2b8a371c9490252 0x43408386f31876 0x1e1e30b84750382) (w 0x34924a4c42908a1 0x41c38782ff0bb6 0x25843718787021a 0x2fec0a54787809e)) (q (w 0x259c0e0806f00d2 0x1b82571c61708ea 0xb2421a8d6f0156 0x12ac07f8101063e) (w 0x1d241be89b7095a 0x178c094831d0852 0x25842ed86e28157 0x31440348d528593))))) (q (q (q (q (w 0xbfc3e482c9129a 0x1b8c3c38ae310d6 0x28e2164c04f12c2 0x7ec67288e10a7e) (w 0x1b8e6ca894911ae 0x28d22d4c2850b51 0x23823c3c57706fa 0x1e2c2088787191a)) (q (w 0x1b8c46b805700da 0x110c08f8d951292 0x23d430c88f101e6 0x88c4d246e38c22) (w 0x2d04648853f059e 0x88e15980c911ae 0x4e43418d7f0cb5 0xc443c3c31305fa))) (q (q (w 0x2d041118cbb00ae 0xacc4db88e11292 0x3cc21486e310be 0x23c43d880c9112e) (w 0x184447a85e30c32 0xb244b08877009e 0x324214861c8dc7 0x1734436461d8bc6)) (q (w 0x182443c861d146b 0x13c3cd861310ea 0x1b8c30b89611473 0x1b4467f46e38592) (w 0x1a0c117835900ae 0xc4c10082fd03d2 0x32ec16789a50622 0x235c5a08c910a7e)))) (q (q (q (w 0x10a44db88e10c3a 0xacc2f188970192 0x17344604ae3809e 0x232446589491677) (w 0x1b8c465886b0c2a 0x127c3a446e392c2 0x85469688e1032a 0x1f54404832115da)) (q (w 0x252602785e305fe 0x24ac26083750a51 0x34bc111853f032a 0xa441a188e111ae) (w 0x2b8c4db861d053a 0x7444a4885f01fa 0x225c02782ff0faa 0x23d430c88f11012))) (q (q (w 0x9411042238c22 0x96316866b03e2 0x88643b82230f61 0x258411086171471) (w 0x88e1908d328443 0x1e94465861d1675 0x182c30a88cd1192 0x1b8c11088cb10d6)) (q (w 0x8864b0804f0592 0x1da4164c8911205 0x2414155819d144e 0x17bc253861b17e6) (w 0x1b8e43b84d50852 0x2384634845111ad 0x1f52495c429157e 0x252640482ff16d2)))))))) (q (q (q (q (q (q (q (w 0x245c22583771255 0x1ec406484370db6 0x23c40798429021e 0x28e617f87d49257) (w 0x11dc0df896d1876 0x135402784430866 0x258443b87b116d3 0x99c11c4b7b8442)) (q (w 0x32ec637c2cf17f7 0x1b9417e86a51903 0xacc5bd80c9086e 0x183c214892b10be) (w 0x88407986e311ea 0x24ae4b08877009e 0x8843718b3d11e9 0x2dee4b088771256))) (q (q (w 0x11dc1638057029d 0x110c219840d1952 0x2a444b84d50852 0x245c0ca844b02a6) (w 0x1b9436d849f0942 0x319405984370e96 0x110c2198329037e 0x13c15984d50852)) (q (w 0x23c45bd885f0153 0x21dc37188f50c1e 0x1ec44b0892b0442 0x1b6c49f82c882a7) (w 0x10cc63280b3086e 0x28e2164c4290886 0x129c15582c90392 0xb2626a88f50c36)))) (q (q (q (w 0x1b8e26a894910ed 0x111402b831f0749 0x13640a784a50942 0x110c219840d08ee) (w 0x3fc080889709aa 0x1b1c38086e310be 0x2cc21b86e112ee 0x110c21981bf18ca)) (q (w 0x23c40a984d50852 0x24ac3d882c90c1e 0x258443b804f0442 0x136c182874082a7) (w 0x186c25389030556 0x24fc43b84d511ea 0x10dc4bb87010db6 0x8e2164c4290192))) (q (q (w 0xb3c26b82fd14f2 0x217c1598cbb1136 0x1a94495874b12ea 0x1b8439d86e50cc6) (w 0x17bc21480c9086e 0x54c164860f11e2 0x258443b804f0442 0x3f44a4885e8473)) (q (w 0xb2430784d50472 0x21dc027822102a6 0x23bc2b5415392c2 0xd94177826f0473) (w 0x17b417e8c931206 0x248c60d8769086a 0x24143748a2712ee 0xb2625385e30852))))) (q (q (q (q (w 0x2b2c48b840f1811 0x357c630803f0eee 0x3cc3cd84a70166 0x1d061be8a3a89af) (w 0xb1461a886f09ae 0x135e0798879009e 0xb2426b80a71091 0x16da164c879009e)) (q (w 0x365c2ba83ff0542 0x1c044248c9309b2 0x156c07980fd127e 0x1b7c3a586db12ee) (w 0x129c16480c9086e 0x21e42cf854b0bc6 0x135402784290c3e 0x8844b087e502a6))) (q (q (w 0x135e206895c8593 0x17344368a1b189d 0x226e214860710ea 0x1bbe20686ef11ed) (w 0x111418f8a0f0869 0xc7e21484a50942 0x25840a9889b0591 0x111617f87d28593)) (q (w 0x43c30a88051a81 0x135a44dc6150f5e 0x3cc08787b3094e 0x324c2d086de89af) (w 0xb222d0c4290bc6 0x182c44d84d71392 0x135e11081530592 0x226e42e80a711e5)))) (q (q (q (w 0x173446c876f189d 0x23be33486808edf 0x324a495c5cd11b1 0x1bfc60b893f0aea) (w 0x11445d88cb910aa 0x252626a8429014e 0x24fc38085a109b1 0x10a421b86db12ee)) (q (w 0x10a44a4876e8b43 0x54c16486150c16 0x88426b889b0442 0x54c16486150c16) (w 0x23dc2df83e889af 0x21721f4c74906fa 0x347407980fd0446 0x23cc25382ff0e96))) (q (q (w 0x16823a5c0c9100a 0x25bc1a245a1894e 0x224465d476f858a 0xaa40e1876f10c2) (w 0x1d2c2d086370f1a 0x1b944bb86a50e02 0x1d2e0648429086e 0x135a111c1b90445)) (q (w 0xb2430586150e96 0x54c1108961009e 0x8865a388f482a7 0x16ca164c96110ed) (w 0xbd443b44d7865e 0xbfc52a87d48b67 0x217c6c387d48edf 0x1ec440480a705fe)))))) (q (q (q (q (q (w 0x21ce0df88729137 0x359a3b7c2ab0edd 0xb243d881d71012 0xcec371494982a6) (w 0x1362371c89b11ea 0xc7c4aec43712f2 0x2a405980ff0202 0x103444b842918a2)) (q (w 0x23d4371885f16d2 0x252446584771136 0x23c43d884430866 0x13c0a982c90ede) (w 0x254c20e84ee8153 0x13b425b84c10e86 0x110c23d81c51472 0x16e2080c4330252))) (q (q (w 0x324c2f684d90aea 0x26c218fc5e3094e 0x6e451c447b8556 0x1d6c18f88f508f6) (w 0x24fc4bb8701138e 0x10a406484370db6 0x13c15581011196 0x40605482c902a6)) (q (w 0x1e2c16680610f0d 0x268c1548b4105be 0x10a4571861d136e 0x178c0648809112e) (w 0x217c07e804f0566 0x23d417f87d51232 0x54c55c804f1012 0x40447880a90592)))) (q (q (q (w 0xaa40e1834a85bf 0x1c0431b878b0652 0x168421b88f512ee 0x40447882df1196) (w 0x10a416480a90192 0x2e62054c153009e 0x18d40274101842a 0x24bc5de886e8593)) (q (w 0x17342a5844310da 0x2a40a9804f05ea 0x32ec68d890485bf 0x1a9448b82ef05fa) (w 0x10a457886e50db6 0x2a42e680fd0192 0xdac436447b809e 0xbd4424847b0b9a))) (q (q (w 0x13c09a80a90852 0xb7c05487790592 0xb2216fc04f14d6 0x3202164c0a90ef2) (w 0xacc07e82fd1682 0xb2406489611092 0x17bc0a9804f19ba 0x156c61542c985be)) (q (w 0x178216fc4f114b6 0x89416d436b8a8a 0x11ee2e687a6844b 0x13b66158d1f15f9) (w 0xdf457b84f101e6 0x25ec4378a1b0aba 0x11d42f085450a92 0x10a44b0879b10ea))))) (q (q (q (q (w 0x13540548153009e 0x3cc57b45b98592 0x33ec37382528dc7 0x21bc129c545042a) (w 0x286c2ae8c2b09e2 0x17344b0887510da 0x2a415d84290886 0x13c2dc80c90592)) (q (w 0x1b9e2618a7c8593 0x245c1678b1b1861 0x1b9436d85450d4a 0x10a457b8af110de) (w 0x13d407e82b30192 0x16e44b088490152 0x923b7c04f0592 0x269465d82cf04ce))) (q (q (w 0x32445a082ef05fa 0x212415980fd0ede 0x32421482c912c2 0x94a012c04f0b72) (w 0x2f3c6c242538b9a 0xb2625284a116f2 0xdf4588871d0e2e 0x1b6c3708af709e2)) (q (w 0x21b41298a5710de 0x110c18e896110d6 0x9402782bb0852 0x16e605485cd058a) (w 0x3404526854b10e9 0x21b4094886b0886 0x94c437476f8b9a 0x16e406489610ede)))) (q (q (q (w 0x54c02782bb0886 0x29c22dcc0250152 0x2f3407f8cb503da 0x13c457b8b11179e) (w 0x1b8438b84bf06ca 0x21d207fc42914ae 0x324c43c8ca108a2 0x21bc2a28c0b0aea)) (q (w 0x295c36d893f01fe 0x212409a804f0852 0x2a4012886b0b72 0x25840548a3512c2) (w 0xb3c17e8bfa804b 0x1ff40eb8d34897f 0x53a2dcc8c30f52 0x275423a81d7044a))) (q (q (w 0x1dbe2a5892e844b 0x121c3c3c2ff0f1d 0x2bdc07982250f26 0x1fd46888d348f1f) (w 0x24663b788c89137 0x1e3c3d282ff1135 0x1e3c12985b88f1f 0x359a2dcc2bb0886)) (q (w 0x230c3d481d70ffa 0x268c4a58a9a8f1f 0x1e1c44dca55053a 0x24be2a289d50f26) (w 0x1fd44a4c1bf1acd 0x1e3e3c7892f0f4a 0x53c05980571531 0x24be23a81d718ba))))))) (q (q (q (q (q (q (w 0x1ecc6158d491a7d 0x10a43d78c870aba 0x1e4c1be836509e2 0x24bc3cc82b30ede) (w 0xd942dc82bb0852 0x1e3c57b80f306fa 0x13b61b284ec8b73 0x1e94276855d1231)) (q (w 0xdf457b80f30b72 0x13c3c784f10852 0x13b6054802502a6 0x238c59e8141192d) (w 0x152c155831f0bc2 0x506221825311be 0x16e62a5854511bd 0xd3a3b7c9b311c5))) (q (q (w 0x156c5ec478f8392 0x24be3c78ae49233 0xaac18f876f1942 0x25dc38089c70eb6) (w 0x10a452b86db127e 0x254e0e48d228edf 0x201405388f3088a 0xaec0a0876f10ba)) (q (w 0x2a40128153009e 0x25dc38086db127e 0x114452b89c70eb6 0x32d20a0c42909da) (w 0xb24588476f8cea 0x13c407f837d15ee 0x1c5c36d871d009e 0x3fe2148a570dc2)))) (q (q (q (w 0x3fc2dc81410dd5 0x10a4221843308a2 0x135418e80a902a6 0x83460840ff89da) (w 0x50658f8601155e 0x242c2ff8c111849 0x1f32106c29d0522 0xb2612987fd090e)) (q (w 0x3f41bb8cf3059d 0x1ef43e68d470566 0x245c37286a50252 0x79c11644518db6) (w 0xb2422844ed83ca 0xd9421c82bb05fe 0x178423c80c90852 0x4a421984430a96))) (q (q (w 0x114617f84508b73 0x11e457a82df0b71 0x10cc2a582ab0bc2 0x1b6c38e81290886) (w 0xd9421c86e10d8e 0x238a16fc0c90852 0xbfc3e68d490c3a 0xb7c46188df0ffa)) (q (w 0x13c0a9802501fe 0x28da2dcc0a90a8a 0x30c4079820115da 0xdf457b89d91856) (w 0x1c7448b84f509e2 0x10a41b284390db6 0xbfc16445ff8192 0x110c2f084790576))))) (q (q (q (q (w 0xd22164c1290866 0x268c57a46018636 0x10a422881d10c02 0x12fe25f8cba88a3) (w 0x1b9435282b301fa 0x79c6d187fc8c03 0x11e41648451001e 0xb7c2ff85b90bc2)) (q (w 0x110c21983650872 0x2a401281530852 0x13c07f80c90252 0xb7e0ce834e8593) (w 0x110c219854b0dd5 0x135409480a902a6 0x1d2a21cc0ff0592 0x50453b44518676))) (q (q (w 0x151422885ef0c02 0x110c21984790bc2 0x2a4012833b02a6 0x10dc26a812909ea) (w 0x10a407f80c90592 0x114207fc439009e 0x1de43d342c98bde 0x1f2a21cc5cd1182)) (q (w 0x21cc3d344519b0e 0x29c42a45b98b9a 0x17fe15585b90b9a 0x173415589b311b1) (w 0x10cc221847901fe 0x2a4012854b0bc2 0x10e42ff84d502a6 0x3fc054802502a6)))) (q (q (q (w 0x8946728c028873 0x23043d3810913aa 0x3cc05541098b9a 0x21543d388d5136e) (w 0xc7402785491806 0x23044ea87a68157 0x2ac2ffc5cd044b 0x9407f81090872)) (q (w 0x2362055c04f0152 0x17fc2a488c11572 0x2a401281530156 0x327446a40ab81fe) (w 0x1142084c5491806 0x11e42e688550ff2 0x29c17f81090bc2 0x13c26a84430866))) (q (q (w 0x3fc054802502a6 0x16e2084c0ab0872 0xaec2218253041a 0xe0c5188d30841b) (w 0x26ca129c40d0852 0x28c4370873b0b52 0x302c2ba89530f96 0x21541298c03119e)) (q (w 0x235446c840d041a 0x9402784290ff2 0x42423d8439063a 0x54c05480ab01fe) (w 0x1f2a055c0a90b9a 0x4263fc848705fe 0xbfc1828d270691 0xacc07e8b41059a)))))) (q (q (q (q (q (w 0x324460810910aa 0x2a401281530b9a 0x42602780ab01fe 0x24fc16482ab063d) (w 0x1d6c4bb87010db6 0x10a40648437138e 0x23640a08854841b 0x17842a585450a92)) (q (w 0x10dc106860108f2 0x4a4064810909aa 0x110c21980ff0156 0xcec0a9804f0852) (w 0x26f2012c0a9004a 0xddc54340a9956a 0x3fe00e83a48157 0x4260d8828d0681))) (q (q (w 0xd2a0a9c3071a31 0x434379420d860a 0x15dc1f44253820e 0x714484834e8593) (w 0xe0e29c886e863f 0x23c2047c08f0489 0x8ca1f4c8d70a76 0x136221cc9cf1346)) (q (w 0x24fc66944518e02 0x369429644878e3a 0x93612689a48b53 0x14e447045b98cd6) (w 0x9f413a85b48bff 0x2ae10080aa84eb 0x30b2197c32f1a6d 0x43c0a745b5960e)))) (q (q (q (w 0x15e62bc8ce08c03 0x118230ec0e116cd 0x119c5fc46eb898a 0x21ce0878bec8e97) (w 0x2ae23ffc53b0ffd 0xd5c3f349098c22 0x1ed629a87b48fcf 0x342081c31d0205)) (q (w 0x7446b840d1863a 0x36006809092c3 0x15e2048c54f1979 0x6d40bb45798aa2) (w 0x98e10282629363 0x26223a4c5390e91 0x6e46964989858a 0x200e00088029367))) (q (q (w 0x17a2164c5390591 0x14d42da45e98622 0x1f0e29d87c28b6b 0x2b321eac1b907a9) (w 0x14dc3f749b79702 0x273e0db8b608fdf 0x13da006c3b70019 0x6e41f34a0f81a6)) (q (w 0x26262f7898887cf 0x5aa518c53b0049 0x1cc1e3416b896e 0xf1e5d3851c80e7) (w 0x196252dc1a1026d 0x179c4d54a7793c6 0x29e606187b88bcf 0x3f44cc85c71555))))) (q (q (q (q (w 0x104c4c381089333 0x29e43ca41098362 0x29e606687cc930f 0x29f641d80cd0f95) (w 0x2a1e0dd816b09d5 0x13a54cc5371075 0xfc0814aaf8a76 0x298c2de41038892)) (q (w 0x2b2e0e587fa94c7 0x4da566c0f309c9 0x79c16d4ae391f2 0xf861f08cd495db) (w 0x5ea576caed1b2d 0x27257ec07501d6 0x2760ad818316ae 0x7fa583c08d0331))) (q (q (w 0x7fe1168caf04b2 0x27258dca330a55 0x1a0204ec0750376 0xd6a175c2eb05ee) (w 0x15d429842f78792 0x24fc226899106ee 0x10c462a435b922e 0x26460558990967b)) (q (w 0x13da1dec3bd0d96 0xc4c59e44f781b6 0x245c17386cb0892 0xb9e07e82c5026a) (w 0x3f448b893f0779 0x1dac2fb43bd894e 0x23e451e4b3d8d4a 0x2d5e020844c9683)))) (q (q (q (w 0xea41d3836319f9 0xd541ab844696c3 0x1b2c5ab82e686ab 0x2fc2173c91701fa) (w 0x10bc22443578356 0x10c43d644478956 0x14c41fd80548f5b 0x1bc32740558712)) (q (w 0xb6410088328713 0x2b4c1d3464f85ae 0xb3c2e283c69067 0x32843fe43c79556) (w 0x26642e483c69557 0x12d625a8ba2878f 0xf1a4ccc2b518d9 0x14e441043c781fa))) (q (q (w 0xe0c43a4ad3904e 0x13602681988707 0xb225abc40709bd 0x522164c7490b82) (w 0x9bc2c2474980ca 0x43c63045858be6 0x1cf22f9c7bd0eda 0x3c0f281e71832)) (q (w 0x236a5b3c0130012 0x33d25b4c5510fde 0x161a5bcc54f0aa2 0x1fbc4ec867b04d6) (w 0x7c1b7426b96d2 0x30e21b7c3a70742 0x17c5ce458781fa 0x1fde21887f68cf7))))))))) (q (q (q (q (q (q (q (q (w 0x2d652d80b505d5 0x296e1be86dd19c5 0x296a55ec2a91579 0x1bfc5bdc9170e3a) (w 0x13745c0c05b00be 0x2fda26ec37d1402 0x129c07e87d11886 0x6a40d8876c8fa3)) (q (w 0x14ec1b28bb49733 0x12162428496973b 0x125e191860f1911 0x2de25d3c1cf09d5) (w 0xb525dac8e5081a 0x27045bf4bcd99be 0x21625ecc365104a 0x2fb647688b7175e))) (q (q (w 0x1174182849f0bf1 0x15545174bf785aa 0x2fe430a88e497f3 0x234441f82f510e2) (w 0x1d8c49185cd0ba2 0x221c18285510bf2 0x221c24f845c910f 0x24f2443c46d022e)) (q (w 0x117422f829b07e6 0x45c44385e10a46 0x23a408b82db08da 0xd945c5429b90b2) (w 0x221e30c8c668a47 0x117249ec37710b5 0x11725c5c12308d2 0x2e2c4744bf98246)))) (q (q (q (w 0x22dc25e8859116e 0x17d418288889717 0x2cbc55a85510aaa 0xb6c46d82010a6e) (w 0x208c0918551186a 0x22262ea88b711a2 0x216a55ac54f1881 0x48c1114c03893e)) (q (w 0x68c0d787cf10e2 0x208c4008c03156a 0x4bc29088da8447 0x1c7419082d50402) (w 0x153c17a898310e2 0x3241bb85530aa2 0x127c0918c5f114e 0x21c2097cab5107e))) (q (q (w 0x88c09781af169a 0x32409b412f91d2 0x2314444812e8447 0x2fb414d87ab1716) (w 0x15aa097c859116e 0x13341c8429b878a 0xbd441a43c588be 0x272443388598ba2)) (q (w 0x152c5fe4889821e 0x115457c8a32916f 0x14a429682db0b16 0xc4c1028c289307) (w 0x127c2ae8924956b 0x1be42e6845d0daa 0x1c3c37b840f014e 0x30dc06989d50e7a))))) (q (q (q (q (w 0x266c62882290c3a 0x3484155830d0bc6 0x1fd405387f08453 0x20243f6861708da) (w 0x1be21eac14507aa 0x185c2368d53014e 0x52430e8c3701a6 0x2af4690822907aa)) (q (w 0x6fc1a2829d18b2 0x2b41744229860a 0x11b46288b1501e2 0x268c3e480a70f8e) (w 0x1f143ea87b70c2e 0x6fc62c83450452 0x29c43442e9860a 0x36ac23683d590d6))) (q (q (w 0x348437980d30296 0x219c3df8877036a 0xf52174c30d05d2 0x1bca1eac46d08ea) (w 0x266c0a5806901a6 0x21dc0da8d2107aa 0xf5618688670f7e 0xc344cd80690452)) (q (w 0x5c06a82e88453 0x6fc58a8c510452 0xc344cd806907aa 0x19844e38b308453) (w 0xf560be839085d3 0x2dfa3bec0610ef9 0xd945bf47b7921e 0x2cc6361890f124b)))) (q (q (q (w 0x5e40bb802d0105 0xfac00883908107 0x2e2e25c8c5682ef 0x31c09e801f0879) (w 0x1c044bb870b0cc6 0x2a362478a8c97db 0x4da5fec5391991 0x2bea601c13b0036)) (q (w 0x18ca604c2f905da 0x246c32e8b4b1806 0x19f2608c6b10d6a 0x1f9a60bc2f905da) (w 0x10f421b8039003e 0x336200fc137027a 0xd7422c403985da 0x30a625382c89833))) (q (q (w 0x2802615c4751631 0x2b2c5824a01881e 0xb6c13c821d16de 0x87623a877905b2) (w 0x9aa565c60919b9 0x1c745e786fb0902 0x19641ed890f122e 0x244c09d88330cb6)) (q (w 0xdf429b84f10a12 0x1bee0e8834887b7 0x110c4528bbd1031 0x17bc42c89ec9227) (w 0x6bc14a84dc90b3 0x5044558867081a 0xb1443d8819116e 0x110c23c88a10f42)))))) (q (q (q (q (q (w 0x14dc42c85091112 0x228c565891309e2 0x219c190864e8283 0x228c2e8883505ea) (w 0x244c0a088af094e 0x2c243da8866852b 0x137630988ab0c2e 0x2c243da831f10cd)) (q (w 0x193e45287ed1156 0x193c52981c51ae9 0x228c45288a109ba 0x206414a8141115e) (w 0x110c5de85d1106a 0x11a462641419032 0x13762a589cc852b 0x132e26584c51a25))) (q (q (w 0x13b2327c54b09d9 0x17343fc47b58556 0x216617a87308ff3 0x4c489c6f30ba2) (w 0x1b324e6c00f0012 0x943664acb8a8a 0x27364e68808960b 0x1b32584c5cf0dad)) (q (w 0x2dbe00780090026 0x30b60f3800f1931 0xa257c95b095d 0xe15980bd019e) (w 0x10da4adc0bd19d5 0x32143664c39885a 0x6fc0a580f1001e 0x4c2198793139a)))) (q (q (q (w 0x24a621c2bb0012 0x3c4cf8195099a 0x8a415840938482 0xd243058615101a) (w 0x3c40b38c43068a 0xc14404846d0296 0x6fc15d8241047a 0x3c00986f9139a)) (q (w 0x10cc3c9800913be 0x17344eb86d48453 0x24009860b101a 0xaac4028899001e) (w 0x241a28349050a 0x1e4c0df8013001e 0x62c22e423d939a 0x14544ab418b847a))) (q (q (w 0x10b421b86db127e 0xbbc3258653020a 0x81410382b305fa 0xca440688010bc6) (w 0x6fc37c818b0126 0x3c3c989df139a 0x24009843301e2 0x11b444c40938576)) (q (w 0x1e4c37c809301e3 0x24e00780090026 0x1f6c04980f118a1 0x1e4c4ef89cd0df2) (w 0x24e009800f0012 0x254078c2a916cd 0x1f6c10380030126 0x1fa411482cd142a))))) (q (q (q (q (w 0xe15989cd0f26 0xd942ae8b310751 0x201429986d50822 0x4c32784ed0fb2) (w 0x79c0f2800f0012 0x15c5a283a68127 0x1044404846d029e 0x273415588050a72)) (q (w 0x24c40440958f26 0x79404a822b00ae 0x3c439e409383ce 0x3c00480130126) (w 0x1b1c36689cd0f26 0x27340df80030d42 0x277c00780130df2 0x317a001c7930012))) (q (q (w 0x142444c8467078a 0x3c00980090f26 0x1be44ef80030dae 0x1e4c00780090026) (w 0x24e2e788088007 0x14e420684830ff1 0x1ed43fa8057100a 0x90c0f389d50872)) (q (w 0x9204ac9cd0f26 0x2dbc40080950a66 0x202404987ed0006 0x2561f583908007) (w 0x1bf4190887305a9 0x3c00480130006 0x36444e6879303ce 0x3c60ea8ca48007)))) (q (q (q (w 0x1142082c3790899 0x1a1c147418b973a 0x173440441d58c96 0x62e206818a8453) (w 0x1f6a11ec3111719 0xea414280570456 0x157436187370b56 0x10340f381e5173a)) (q (w 0x24c3f683650a76 0x3c00480130daa 0x90618980908127 0x90e1b08563120d) (w 0x1c22049c2290125 0x13c6d180c917b2 0x20040f384430852 0x8a6009800f0012))) (q (q (w 0x249438c89c70879 0x151439887090192 0x1be423485e10ba2 0xd942ae853b0452) (w 0x1fd430b85cf0fda 0x4c00780090126 0x27542a287fc8453 0x1f6c11487930006)) (q (w 0x4c36a80930fea 0x2c32049c00f0012 0x17340494229838a 0xf2c2744093939a) (w 0x1d5c38a89248563 0xf1624584e8874f 0xfae0f28c630f25 0x10e630881c518ed))))))) (q (q (q (q (q (q (w 0x2400780931131 0x11a422c40938026 0x120e17c815288a3 0xeec1da85d10e85) (w 0x122e42c8093075e 0x2662276c39309f9 0x300c5a582cd00b6 0x145632e869f0276)) (q (w 0x193e05c80c70c5d 0x14b4293827d06e9 0x9f4565889884fb 0x24c1da85ef06ba) (w 0x14e44e846538b3e 0x173436a869f881a 0xebc1da83bb0e86 0x194e32987090126))) (q (q (w 0x329c1ae84bd08a1 0xeec1d783b50ca6 0x28ba329c8990126 0x133c61e46cd8b82) (w 0x2d6432986f50df3 0xebc1dd83b50916 0x127c0c5448b8126 0x122e24588988ca7)) (q (w 0x2c1237ac5cd0fe5 0x122e2458b930d5e 0x18ee2068b9d0c75 0x243c41282bf0a09) (w 0x122a282c36512ee 0x24c1dd83af076a 0xebc1da86f50a76 0x122e58480930776)))) (q (q (q (w 0x2262357ccef1355 0x704006448b8916 0x12cc0be44c18982 0x1bf63068ba28deb) (w 0x2ff239ec5c10895 0x1e4e2148435141a 0x3ba05ac6630169 0x22ba077c5c10b7e)) (q (w 0x3bc2f647d98b9e 0x1f0606f87c08fd3 0x1b9a313c0b70c4d 0x1dbc3d646e78c12) (w 0x25cc21a476f9006 0x296a3d6c977121e 0x1c743648c310cf6 0x13c43888719122e))) (q (q (w 0x16c5bd46c986fa 0xfc404d47f380be 0x1fd60e683f18146 0x27ca39ec73d0bd9) (w 0x4ea3fcc4a50802 0x200602d820714ee 0x200e29383f908b1 0x203624a848f0015)) (q (w 0x283a42cc38515bd 0x95c4164873836a 0x95e2f189970bee 0xd3a483cb2713ad) (w 0x203a483c907050a 0x13c40749738ef2 0x107c20c8d12932f 0x267e2ba8c529333))))) (q (q (q (q (w 0x20da4e8c83f155d 0x20ec40789d1131e 0x27462e788350b9a 0x25ce4e889731085) (w 0x36aa077c0ef0bb1 0x16fc5db49d181a6 0x15742d189470e6e 0x275e0918c348b7f)) (q (w 0x1174090811b1831 0x1a9439087e293bf 0x27ce0e68bb88fc7 0x13a427784b31331) (w 0x2e2c2498d129333 0x26660e78999091a 0x203a43fc61710fd 0x2f7a507c60906d6))) (q (q (w 0x12ec507845902fa 0x203a43fc46910fe 0x13b44a74a0f852a 0x1d443ab871d0e2a) (w 0x14ec53344ed89e2 0x156c3808a62929f 0x178c21a85d912ee 0x2a0c3c845d986ca)) (q (w 0x20dc23687970386 0xd3c0ce85d90852 0x173c41d883506ca 0x152c2f082ab0b9a) (w 0x2f0436d45d98c2a 0x1bfc49f811294b7 0x178c0c584d91076 0x44c41d4a63881a)))) (q (q (q (w 0x1bfc491893f145e 0x178c5d881138e02 0x1c4c1008b2a94ef 0x16f42ba855b03fe) (w 0x7fe27885370b76 0x1c5c2ddc1e913c1 0x20d2557c4dd1507 0x173c2fe883b0ca6)) (q (w 0x178c08946538b9a 0x157429a8b7e8227 0x2b7e2148bbe9597 0x2114582c60b1841) (w 0x2cc62678b909657 0x2e6c2a089410995 0x182c3ef8589174a 0x2ace5ce8ab2968b))) (q (q (w 0x253c2df85750ca5 0x173432b883b081a 0x1b8402b8aae8b7f 0x14dc3cb881710fa) (w 0x22dc41e846d09e2 0x195c2df8843168a 0x20e430585cd1076 0x20d459587bb10fe)) (q (w 0x16fe40788450b9e 0x20ec4a785371591 0x203c41f85cd009e 0x20dc41a88450ca7) (w 0x16fe42285cf0b7e 0x1a9a43ec8b7101d 0x1d92353c3110626 0x1f8e2fa876b0fc6)))))) (q (q (q (q (q (w 0x21fe24f84a713d5 0x2c5a4f5c40d0b45 0x298c41a4aaf8c2a 0x2b262e6884494c7) (w 0x20ea58bc23b1b05 0x330a564cac90a76 0x178c2a28c0b0aea 0x2cae41d855d108e)) (q (w 0x178c51784ed128d 0x20f43b084ed8aba 0x16fc423883b1656 0x2b242cf880f108a) (w 0x126a3b0c8450b9a 0x1d84421849b8c2a 0x21123b0c845101e 0xe9c3f44ac98b9e))) (q (q (w 0x173454c883c874f 0x29543dd4a99977a 0xaac2df88470bb2 0x240a2ecc8450c2a) (w 0x56c0cb43b98772 0x2d160dc89509657 0x17d22ecc5d9101d 0x3ee2f18cc701f6)) (q (w 0x298c2f8894f128d 0x2442f1840d1592 0xc4c2ec88431062 0x16fc4238311108a) (w 0x128c0898be08be3 0x287c4c54113908a 0x10162be84050952 0x210c20281130be1)))) (q (q (q (w 0x44e2df88470bb2 0xee625380fd0771 0x119423988370f2e 0x3ec517883a880b) (w 0x1b6c4e3893f0eb6 0x17144f245f18bc6 0x14ec52b8a2f13cb 0x2d6641d86570aba)) (q (w 0x252c03c81f504b9 0x1dcc55e87bb0552 0x137c31b855b0346 0x1da449187070bda) (w 0x203c5ac80fb0ec6 0x29c41b846d0f2e 0x17c42f187df081a 0x44c3b08405106a))) (q (q (w 0x16fc42385d91086 0x2d3441640fb908a 0x29dc42140fb81f6 0x3ec41b84a70bb2) (w 0x3ee42285bf108e 0x265a089c5751315 0x173441a883b0a76 0x203a202c83f0b9e)) (q (w 0x211430b87df063e 0x137a07dc0fb1072 0xf545ed45bf95c6 0x17c02d8a7087ab) (w 0xfe01f80d08bb3 0x1a9a2f8cbc50c09 0x8544c146a7861a 0x145413283408ec3))))) (q (q (q (q (w 0x1e5c416830d19ee 0x20c407981630246 0x1aec38185e3107e 0x137c37f893f0e16) (w 0x6bc0b18796932f 0x29de564883482c7 0x15dc38e893f1445 0x18e32180629447)) (q (w 0x190e26384cd1a25 0x1462571c11b0e61 0x2d9e2e2845906ee 0x822499c93319ed) (w 0x16142fb4b6f8082 0x12a420084d88b0b 0x2e2e0368b5a96f7 0x2e4e06387e70869))) (q (q (w 0x16dc2de860f0b39 0x16de1c5845e8b3b 0x1b3a5d1c11d05b5 0x129c2c088f7138a) (w 0x5f6265817c8b03 0xbb428e85691549 0x243c38e8b7f179e 0x13c429b87010dfe)) (q (w 0x14763db87368997 0x19f4487866d1795 0x9442c1870105da 0x178c4938bc709b6) (w 0x2b8a128c4f1035e 0x123c54547378242 0x60e0c1809a8f6f 0x27a4e2c1ad17e1)))) (q (q (q (w 0x29fc14b4a8b810e 0x19ec5e488dc94ff 0x1b1c3858b7f0a02 0x196c32f8663121e) (w 0x2e2a46ec4f10a6e 0xdd2552c2ad036e 0x14742d2427f84fe 0x31921bac5770a6a)) (q (w 0xf4c1b9451d837e 0x1574510402f805e 0xdce487897706ca 0x25322d2c0c50c4d) (w 0xc6c67c46278222 0x4e218dc1b7052e 0x1424135494d953a 0x10bc5c1858084d7))) (q (q (w 0x140447b844d06d2 0x243c4fa8721179e 0x13c425387630eca 0x288629b884106fa) (w 0x10bc2c0836901fd 0x1fbc2268bcf007a 0x288429b89d911ee 0x1d8c48784a706fa)) (q (w 0x1d9439089fb13ea 0xc742848b6909e2 0x1bda01ec7650e42 0xe2c10c40ff8916) (w 0x24e04988048433 0x14f629f853d1051 0x179229fc2ff0f71 0xb843ce45818856)))))))) (q (q (q (q (q (q (w 0x43608687488bcb 0xb3a37bc423174d 0x2ba23a4c2cd0416 0x1e764d6811d155a) (w 0x262a402cb930879 0x18024ecc90304de 0xb420e0c1c108ea 0x288621480fd158e)) (q (w 0x24a556c159032d 0x1ed40494aab9556 0x2b1e0df8c748f6b 0x1792401c3851005) (w 0x18644a845e58a9e 0x1fe61bc87f895c7 0x29fa3d6c3650f59 0xd543aa4a7f839a))) (q (q (w 0x1d5607c880086ab 0x12d2400c6ad182d 0x130c37e44b58c1a 0x2dfe00580fe96d3) (w 0x16125c1c15b02ae 0x341c39983ab0956 0x4ec07c8d689717 0xeac2ec8b93827a)) (q (w 0x22a25d2c4a91756 0x17c02d86331ad2 0x3f45f946339726 0x4a468748a9835e) (w 0x42c08a870e9727 0x2ede07182c2974f 0x30c210ecc2b0439 0x1446288850f0e9a)))) (q (q (q (w 0xac625e82b11619 0x147a0bbc17708a1 0xb32137c26704de 0xf12228c2b3164e) (w 0x2a5409c43c5896e 0x24ca3a6c061184e 0x1c9c39186a50ece 0x4440a74727861a)) (q (w 0x272607989c89267 0x12260ad848d0911 0x25421cbc3971409 0x56c2f84a958c2a) (w 0x2c363078b7c8be3 0x35aa086c1bd0219 0x10f421b842b085a 0x7e061801e964f))) (q (q (w 0x136c250840b09bd 0x96c1eb855696fb 0xf5e25389d884b7 0x33da2abc1af09bd) (w 0x14ac42385750bc6 0x1d8c22583770a5e 0x14ae07d882f0dd2 0x25dc50c86570869)) (q (w 0x20b407e82010a56 0x14be25385588a57 0x80c3838c1116f9 0xa2466d82d30d72) (w 0x1c0a101c1af01fa 0xbe43418b7d0a2a 0x80c07e81af05da 0x20c407d882f105a))))) (q (q (q (q (w 0x14243a74203907e 0x245c56782cc8a2b 0xdc42204acf9236 0x2df6327843686e3) (w 0x1a94286876b19ed 0x10a428882d11442 0xba2288c30d01fa 0x1dac5c5837f1ad2)) (q (w 0x1a7435186a51836 0x2b0c2954bb98bc6 0xddc5dc82d10402 0x10a4421854b1062) (w 0x1564256830d01fa 0x20b42f18511107a 0x3ec417883f009e 0x33dc15a89368a57))) (q (q (w 0x1da417c82cd1716 0x1ba451386a51836 0x14ac2258a210de2 0x156418684ad0a22) (w 0x10a420288310bc6 0x20fc2e78835009e 0x1e5c07e80fb105e 0x210a166c82d12e6)) (q (w 0xb34423840516d2 0x29c4327868c8897 0xad417c867d0d02 0x81428586d1056e) (w 0x148215ac977040e 0xb3c18285c7133e 0x170c64a450b85a2 0x112c41e850b056a)))) (q (q (q (w 0x1bb435286630e46 0x20c461886f10dd2 0x10a420288430c26 0x20fc2e78835009e) (w 0x1e5c07e80fb105e 0xb34423882d12e6 0x1454650883c856b 0x211c15a84051086)) (q (w 0x20d40278a99059a 0x203c221883f0b9e 0xad45078836856b 0x1dcc4cc8698859b) (w 0x173441a883b065a 0x1e5c07d882f0b9e 0xad441b846912e6 0x1a0215ac2cd1086))) (q (q (w 0x29a466044058c9e 0x173441d85e316b2 0x20d416688430897 0xad430488471592) (w 0xb3639b845c856b 0x58a285c49f142d 0xe445ed4163898e 0x1dca263c3b71942)) (q (w 0x265c1ff840f154a 0x117417d87bb05f2 0x178c1868a17093e 0x58c00284c7108e) (w 0xad441c80fb105e 0x1cdc285845c8a23 0x20bc0b185e3061a 0x58e15a883901f6)))))) (q (q (q (q (q (w 0x58c423817d098d 0x29da0b1c3b10a22 0xddc2e6883b0c76 0x5f615a883917b6) (w 0x211c564844b1069 0x58e0b1884302fa 0x285c0d781110f2d 0xeb41c8887f08be)) (q (w 0x3ec417830d0bc6 0x2e920bec2b51072 0x132c05c8b5711ba 0x6bc1288b37109a) (w 0x44422c879706ee 0x20c441f8c5b01e6 0x20e41868ac9106a 0x14dc07d882f056a))) (q (q (w 0x5f4689864307b2 0x20f42e6883b0cae 0x20d400c800502c6 0xe1443f417d9592) (w 0x18ca128c2b51072 0xe21d8c6e50cc6 0x213432c8d69089e 0x3cc08887970c66)) (q (w 0x3ec417865708ba 0x1734418883f0756 0x12a4128800b0782 0x58c59b8a17093e) (w 0x178c1868ac9106a 0x3ec41782b51072 0x444690416382fa 0x6bc0d487970f76)))) (q (q (q (w 0xad441c816302fb 0x20ba0b1c0fb105e 0xad441c80fb02fa 0x2004241873482fb) (w 0x2e402d85d90c5e 0x198c4918c3f0276 0x28f438587010d76 0xeb42c78a4684a3)) (q (w 0x11641c880950b9a 0x152c6508607000a 0x117407982511086 0x26ec3cb8ac9106a) (w 0x20bc418883f099e 0x6415a883901f6 0x58e0be8163108e 0x144eb812317fd))) (q (q (w 0x1e720b1c163105a 0x1cc45748cab07e6 0x11620bec163135a 0x62c31d849f06ee) (w 0xb360b182cc87e7 0x31ec3b9444b899e 0x6740d781b10f2e 0x211c2f1830d142e)) (q (w 0x3ec41784570896 0x5f441682b51072 0x117a0bec2cd093e 0x58e0b1817d0e6e) (w 0x10ac2c08a2b177d 0xbe41848aff0cce 0x285c623870105da 0x5f62f184db05f6))))) (q (q (q (q (w 0x203a166c56715fd 0x195c41a416382c6 0x2982184c5cf0b9a 0x198c09d839d067a) (w 0x10340d78a3d0e16 0x20f45de880e867b 0x28f438189fb17fa 0x20dc07d882f035e)) (q (w 0x20e4206830902c6 0x1ca225c843056a 0x120c322867f05f2 0x28f43858705016a) (w 0xc2c1838091081a 0x4ec02d8c03138a 0x20c441f865d035e 0x6bc07e8c2f0ff2))) (q (q (w 0x3ec41782b51072 0x2d63818a3e80e7 0x112c416820300e6 0xad441c80fb105e) (w 0x210c1848163106e 0x10d44bc84da8897 0x20d44238429094e 0x20bc0d785cf116e)) (q (w 0x20dc15a883901f6 0x203c225830902c6 0x1eec0da86008897 0x1e5c07d882f05f6) (w 0x13a227c0570896 0x58c41b883f129e 0x211c43e8843101e 0x113e227882c88af)))) (q (q (w 0x20e422780a708ad 0x28640b18837056a 0x24141b6803e889f 0x25dc4fa8435086e) (w 0x1d8c3b28429067e 0x20bc2e78257106a 0x129c225879701f6 0x58c41b82b51072)) (w 0x7f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,10939588632),(5,119860593524869),(6,8191286701821307068551),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,6896712543703238274698767224774681),(16,1315079681447600149),(18,761166618121920597),(23,14228693133),(25,116561924366485),(26,594281345004011761899538546821),(28,32039854985043497655476270),(30,115759333165021759170863128),(31,75263602075168267345231900),(38,8191250689517230932103),(39,6235476935654773530676),(42,8523328098446211088519),(49,19948161548430509430849540),(57,69955674043865076584679169889124384793),(62,57732591180710308773789829),(65,66498447125093785481199760),(71,837764099563708551),(72,34156176199688194714189870),(73,1966243),(74,126457864577158),(78,68007870329103000978653317),(83,572010484829167671),(84,13245334264205454065726),(85,1044962114592628775),(90,1891573972412669977),(95,968379483134885942),(104,15717068780757343856017412),(119,486445941139349586),(120,279807698175894996663237214240),(123,15089828501747556081668),(125,12953485364),(127,131951194325124),(128,9187518997881305768087),(129,6936816843473419098913175859511300),(130,1540282755446333462),(132,508960088569397265),(134,84122572824711),(137,210022760964190),(149,1062190940680720776838831611925),(151,7181353014),(154,1491011),(160,9187505485982911357012),(169,14905446628856175190060),(175,12752216211),(176,15680241429891399680048),(177,1121515068900933684),(178,6715425574331791884309),(180,11363649242107861958661),(181,136354543165644),(187,616563661100781970225081491660),(190,21103644623548494571697600488886771744),(193,53198639719288235845845128),(195,572019281995890755),(197,508962289740398677),(207,25692699063457092894621713),(224,1121520014555553928),(234,32038895664264827462058000),(237,15089819494550180372486),(238,7969754636150751002757),(239,633902075796053850299794063534),(240,1261096415543894036),(241,8117540287060441800852),(247,1315079681447600132),(248,1315106069726666756),(252,125906229469332),(255,2854823456165868328985008025703550804057301060),(257,450664580131162136031273582617),(260,32038674285319895036256262),(261,1324114369768120326),(262,1153027619291398207),(268,1044962121572868231),(269,140204444229727),(270,616566985646740855215235473558),(271,1035927981531652230),(272,136351724019838),(273,10330559516384881221654),(274,75264192587187691981635608),(276,9445746394417134698689),(284,277331515939669825596911108140),(286,1720444884026351671),(288,2576145827059189989532399892381751),(289,1711554782961508429),(290,102266259734690),(293,13577312605488242360365),(294,762659319474357768217977626628),(296,153825244086812536931326191858861165690884),(297,864775251229179968),(301,15906668685),(305,108210298305266000844955695),(308,1396146124410445839),(309,59485508672314747789346716269643661378),(310,8191061518541202309262),(311,13208337187766832455727),(313,128452426897000134244352014),(314,9445818463007429484711),(315,14093884496541143916583),(317,999899734335553686),(318,9372026980913873797318),(319,1144046262788145343),(320,77077876473537963310186646),(330,1121528813467656361),(331,869296994543485073),(332,9445818439364641046688),(333,13429734148748914237484),(339,1153061708514181295),(344,9445746394417134674080),(346,136904298627124),(348,262462330902642123870004674578),(355,3837305618385259233288),(356,572019281996005463),(357,767606847874518221259964350482),(358,2576140875299512566953202514608172),(361,19647332212727234408218646),(366,869291496649801881),(367,140750441807905),(369,1396146124343336982),(371,1022576859608056048777141886980),(372,15827698275141298602004),(373,1819512527936405533),(379,125358352932996),(388,136901277818932),(395,13245334269153927553118),(396,869299743725289634),(397,58337201673477412225163406),(398,548888),(399,1153045212618367138),(405,34155881083312062117453853),(406,4169419070954329546769),(407,140200551743650),(409,38387564200834382403084296),(412,140752589430960),(414,279807093454604671527216685078),(415,4685909891720541683777),(424,126045163959114853190877234),(426,14648255077280829849604),(427,1261043631469543441),(428,224307217989731),(429,124830114018639879542071318),(430,896305396087570564),(437,1153058409308422313),(439,812186592599971418776158175302),(440,8117540287063461625989),(441,15385093521413042249748),(442,38387564223370526038982704),(449,1080990367291875392),(451,999917878962151559),(452,1116985626589282441),(454,126458200178887),(455,68010194893611054185111712),(456,126457663250566),(458,6937425968303602832920809016836116),(459,12987079842775071121479),(460,1148513574035144861),(461,107598382910851809831845897),(467,486445941273698389),(469,15053020595190753755202),(471,923326993851793540),(472,123625246117896358929367065),(473,32644834507279763107266628),(474,932334193106534532),(476,4685909891718998056985),(477,986377388634980484),(478,1022608598670229528097451335705),(479,9445746396616225054880),(482,9445746396066469290144),(483,31435871731111196889497625),(490,77077507502626044578029774),(491,1720444883154165807),(493,20937612818534210665086773302172762120),(494,38387158345452511361024053),(496,2251609936497299083896645445173292),(497,1860056472676393039),(499,7121258456904046452884),(500,136355549839465),(501,99516742344728),(504,7637744768020833730696),(505,7969961775891596714069),(510,1085494518219399313),(514,2150145887743171632728846970822662),(517,123314603042287727034376258),(522,2271892347914856037619194541916176),(540,1148541614803255489),(541,1013428675696337044),(546,131951865233461),(547,1540300897656692758),(551,1121515066551074825),(552,93701196622382193034305558),(553,1914087020935282696),(573,136899399024664),(578,1008927826794610843),(579,124826276857169123925016614),(580,123709958086813),(581,80273342496881),(587,1148550411634352311),(588,123160135106716),(589,1121528812863496361),(590,4501491996077509025817),(599,262472306053458114634320543810),(600,1013431426018943123),(602,1148550411634614491),(607,51510140682745135012004145957431353366),(608,1013423726082072711),(617,16711483476),(619,9408839379524223475862),(622,9187564022331767816328),(626,11437553318590417379350),(630,4685981961960238669925),(633,28723593324),(635,990909026748571795),(637,572019281861812311),(641,13208440776058035019846),(642,126034501659974905014927413),(654,614085967227608368365580763284),(657,1603340298196131925),(663,4685909891719199383577),(670,15638257893),(671,11275567157),(683,1585320400517603353),(684,4685896380920317272089),(693,13429734148748914294828),(696,1035946675980648595),(697,1144045712428294318),(700,279808000370424893023302664236),(706,945896811412547764048678862926),(707,84628017354219986402648089),(710,1085495069048692902),(712,6493974569610130817159),(716,1080995317645164718),(717,1144046262788087982),(718,4888645092304779248445423617441966),(720,4685981954812272091156),(722,14499438108649850052614),(723,1035949974583173326),(724,9372026980913873535142),(729,16644571189),(730,34156213174254881670037540),(731,1040450275608019079),(732,960734561463297070718536327172),(733,13134824931601100324949),(735,3579028655863706599444),(741,1927607717301207090),(748,1787965337627672585),(754,4021678473082940276764),(755,2576170584952838601561957374214188),(756,4685968444562810036279),(760,631421964071223011381980954781),(761,51082871952001190483689488),(767,136354877808745),(769,1153061706366836926),(782,707149264137011284),(784,77078171625947843949756606),(785,1751936540138848260),(786,8191210140627708854419),(787,972895729965277320),(788,972861642218995745),(789,3837359660480470450184),(790,1751958533056086060),(791,1823994134176776196),(792,3318039),(793,123622995615119366364069913),(794,105563317248024),(795,1585329197751148561),(796,62870636653085369849487502),(797,508962289740324934),(798,12886376616),(799,3547445),(800,136904231616608),(804,3481873),(805,1769972931565568044),(806,7969808679346279424133),(807,14942245541958624911366),(808,3186967),(809,9408960972860972245044),(810,13577312602188096602157),(811,1026919676791791668),(814,3449113),(816,3514649),(817,3547417),(818,3219739),(820,3318049),(822,3252517),(824,3350821),(826,3252519),(828,117110270566547),(829,12101532542244747419653),(830,1783483730447679532),(831,14942340130748496445506),(832,1819512527466643500),(833,1842030525603495980),(834,15237560095721782919194),(840,2531609),(841,3136306818988283953160),(842,1148550409083961504),(845,990912325283455124),(847,572019281996062817),(850,3547447),(851,38387305766265119305990172),(854,3113067),(855,285879952189649323800356369704677015495351146732011564),(861,3547457),(862,77379812613877415105822880),(866,4685909891720541290516),(867,3481929),(868,7241077751165384189684190292418566),(869,15237433991081509568534),(870,208914793406547),(871,14610298737421724516418),(872,1878068121400131634),(873,1945622115810689074),(874,1026900988382969956),(875,954843394345042004),(876,136349105725449),(878,1540287703248216083),(879,549498533872025620),(881,680100175360483413),(883,9408960997608910422173),(885,1148538315932745878),(887,4169428084752600719442),(889,864771401797632064),(890,1013430327178879111),(891,77380144799411771899355281),(892,140204444410049),(893,1153045212618539165),(894,1148550411634614494),(899,3514721),(900,1035908187637710950),(902,684627416702812184),(903,1008886589873487968),(905,15385071003414905397316),(906,3449189),(907,3481957),(909,257522057164172478927826354196),(910,3383655),(912,3449191),(913,3481959),(914,62871706577752443885592712),(915,13245334262553636167702),(917,2271899778577775274351287710793772),(919,7674638256168252850309),(920,810728206269186100),(924,140750441693329),(925,3481969),(926,14021065786471286882326),(927,31435023095294520595759112),(928,4685936918815998386196),(929,136354073264332),(930,1116993323170717828),(931,1044962120432017577),(932,93702598165046504173256710),(933,999917329071923353),(934,34155991633139125805285393),(935,1035926876180766772),(937,186926976639058),(938,3800277004653611393031),(943,3137877),(944,8892375605649710964905),(951,56830784629256405100430172050558476307),(956,1121528813467279513),(957,38387564205356125449076774),(958,954842291477094409),(963,85772107948056),(967,1153027619291373721),(968,3579051200253008257049),(969,4169428079254438543428),(975,9445602261083559821457),(982,1878058225996832804),(986,127556302217379),(987,122060489269405),(992,8301850071023783952520),(993,508962289739923488),(1000,38387195238940657437827097),(1004,139654687866964),(1006,3800421139084684238868),(1009,314473646274736963220564008998),(1011,32039670540121858879045636),(1012,1711427239008837717),(1013,126457663250575),(1015,1612349146651205719),(1017,8376892688969767052951997208797193),(1018,62569032400989367489888392),(1019,1540282755445891091),(1020,436896997912608790),(1021,954862087519248519),(1023,1603343596529541197),(1025,1044962121640239311),(1026,841831266384576189692098322438),(1027,1878068120527716429),(1029,7969961813278951940243),(1030,995412629462950021),(1035,1531279404347662361),(1042,1531279404348096532),(1049,31435023104301719850500104),(1056,4685968447862754517079),(1061,120411020517526),(1062,3136252754899148914708),(1068,1040455223477985487),(1069,122060220711095),(1074,3136252754899148898312),(1081,120956816400531),(1086,9408961006404734713908),(1088,107606942546880832981344324),(1090,15385399766187703443524),(1091,72846082666534654589804701),(1092,1121512867729973332),(1094,14647012062339038109700),(1095,72845344589573134576918664),(1096,106114684551231),(1098,1720444883154198590),(1100,136349240836228),(1101,1153027618821652637),(1102,8301994206003068993669),(1108,29319919505398866802827289),(1116,881501563393400308432514744324),(1123,14093884496543895789647),(1129,8302025743299115614368),(1139,186923755462741),(1141,1531279404348096589),(1143,1301598570319036460),(1147,1540287703718486098),(1148,2892057),(1149,29319919496375722414645270),(1150,99517413433477),(1151,193520556580881),(1152,99517144998021),(1153,210015244501054),(1154,1540282755446382614),(1155,77378373619194486019907685),(1156,17114603713),(1157,1148524020670759074),(1158,38386973864499874327953428),(1159,3416421),(1160,279807698323500494243930701892),(1161,1121501870130512004),(1162,1148536666665377990),(1163,3383639),(1164,9445818460804647592017),(1165,3383607),(1166,2547993),(1167,18740379584583234373206036),(1168,25691961310803128658108438),(1169,3416445),(1170,13134568226422474448981),(1171,549498534677430304),(1172,4501460470880117825568),(1173,139654687866980),(1174,131401304367238),(1175,77380624270617207007854645),(1176,14093884496544566927422),(1177,972895727750684808),(1178,1720444884026400827),(1180,1396149973036736534),(1181,186922815889428),(1182,122060220588103),(1183,3383679),(1184,9445818464106941358256),(1185,9482770505089715929152),(1186,4685981960860726853680),(1187,4501514521223411597392),(1188,1153027618821652633),(1189,106115691282594),(1190,10330933365181262250004),(1192,1153054008711332000),(1193,77380661164101506740494489),(1194,136350247157824),(1195,1860053722890649650),(1196,1535794549719973938),(1197,14647097636781151133702),(1198,3579091735399373602836),(1199,3137889),(1200,8892344059559316570269),(1201,93696436884977388666396697),(1202,1855536379099480096),(1203,7969682573058013659200),(1204,140754602934465),(1205,140754602877121),(1206,136349710737540),(1207,106115690905654),(1208,140204377366732),(1210,17114259606),(1211,3416405),(1213,128105990357056),(1214,1878030185027371028),(1215,228704928792608),(1216,3579051200253008281620),(1217,8892375605649710964902),(1218,3579091736498885148704),(1219,756690509506453525),(1220,9408663684156731105303),(1221,210015244632158),(1222,3449173),(1223,15101255833),(1224,63477573957288180182837350397078986774),(1225,12282150975),(1226,210015244632126),(1229,7969682573058013397020),(1230,69823731201487537983512728),(1232,689132662241525788),(1233,869296994543542434),(1234,11363577185613537116185),(1235,14130714927699797540944),(1236,1116976830227316788),(1237,262470492037476332793191841836),(1238,118209782292615),(1239,136902083248192),(1240,990878240020308116),(1241,7121298989300692787355),(1242,117660629778485),(1243,7748194942241286616875219410231340),(1244,59848580340445931772117127),(1246,14093884491596093440062),(1247,3416373),(1248,2924885),(1249,86321730322579),(1250,1261061223655587857),(1251,3514709),(1252,12953509911),(1253,7822144650911939199040),(1254,1573027),(1255,779215654804922503),(1256,9187491944945446731923),(1257,118208037290131),(1258,1121523865665151129),(1260,210015244501039),(1261,8560158544446727987336),(1262,9445818439365110866080),(1263,999917878961782916),(1264,13134550210374361849892),(1265,1860016886029533206),(1266,14056905430107817664580),(1267,15348200035464847687728),(1268,114861087454136391298752580),(1269,13577312605488510992481),(1270,9482747966750613733440),(1271,116558702215221),(1272,7969714102104837128325),(1273,1153054008711291025),(1274,3449175),(1275,3137879),(1276,9150557926050648621188),(1277,3449161),(1278,1117016417277452433),(1279,3837359660480604667912),(1280,31435650401707508222795784),(1281,3137847),(1282,1585336894333050960),(1283,118209647976595),(1284,56493954600969034386773374402056871957),(1285,12618144956902162448454),(1286,2793801),(1288,11806488200064608370720),(1289,77380144799411770892746909),(1290,1396149973036736550),(1291,4686022487209387999264),(1293,1026926273861558336),(1294,5940522681410972680260),(1295,210562987049040),(1296,26297272838396777641328665),(1297,124826276857169123924820030),(1298,13208364209916567248966),(1299,3514711),(1300,2810167),(1302,11437553318590417379366),(1303,208915397484645),(1304,6235508461952616292437),(1305,117661570228358),(1306,136902083379264),(1307,1080989267109191734),(1308,16644276277),(1309,4685909891720541683732),(1310,193521630584864),(1311,1585329197751476249),(1312,136903559659604),(1313,9445818464106941382829),(1314,188572754493472),(1315,77380144857964065150599372),(1316,1531271707766267929),(1317,9445881489758014931089),(1318,9445854489604888641688),(1319,28412966863738020437475350),(1320,28412966809694825110355993),(1321,116561118134325),(1322,140750441808029),(1323,186923755413586),(1324,12101573076290661130248),(1325,1535797300109885502),(1326,34156213156237183216386080),(1327,186923755413524),(1329,616558219273958838063055224884),(1330,810733700538114069),(1331,136901278072884),(1332,3121493),(1333,139650862661685),(1334,3837359660480604962848),(1335,1531279404347858969),(1336,1787965337157812228),(1337,16711483492),(1338,14093884496544566927454),(1339,12080283700),(1340,8486204891529061244949),(1341,99516339634323),(1342,8412526031313100775445),(1343,66498041319243261519470732),(1344,186926976639044),(1345,15680475613773018447957),(1346,1261021641035644935),(1347,77380403053827703516528797),(1348,4169419077552741859360),(1349,7674638256168252833927),(1350,140202431127709),(1351,4169401056556021448724),(1352,1720444884228038750),(1353,11363577184513824161817),(1354,1121528811319738528),(1355,8707655931444088512657),(1357,12752216221),(1358,92368640614409),(1359,3579028655863706583048),(1360,864776896871931929),(1361,1720444882952634419),(1363,106115154444448),(1364,1585320401456832537),(1365,140204443983974),(1366,8191210155471317213326),(1367,1121528813870317761),(1368,1157562006385262718),(1369,508962289740324896),(1370,314473646274736963223181254703),(1371,3136315805293932101652),(1372,140754602959041),(1373,136903559774294),(1374,106115624149137),(1375,463918596079403028),(1376,1040437078246555702),(1378,38386973832974677137874966),(1379,869287647083921543),(1381,1603343596663906372),(1382,11437661439067005837365),(1383,15237402456538739040278),(1384,136903425556564),(1385,131956831748201),(1386,10330415389651463372805),(1387,1144031964371361887),(1388,106115624206493),(1389,1535784652907249672),(1390,12282282007),(1391,3579091736499086163988),(1392,594278926303732231058777817224),(1393,1085491218207752352),(1394,139648446742581),(1395,1013430327178879174),(1397,9150584978438899556484),(1398,12282331286),(1399,140754602959038),(1400,102767107247278954608328724),(1401,38387564200843730533793814),(1402,1153045212618424477),(1403,463926292795531286),(1404,13356163207),(1405,2576128491667288936085707345477676),(1406,8117526747124300128389),(1407,314470321470415540720478142508),(1408,1116998822943662096),(1409,77380144799408473029337248),(1410,140204444229789),(1411,8191286718314249896081),(1412,1121476580557750356),(1413,1116971878934913049),(1414,77077913376038258994585776),(1415,77379554476576516559077533),(1416,463926293265309781),(1417,972895727079465095),(1418,972865490711134341),(1419,70126110063690805383864486),(1420,1121528813870391512),(1421,71939646596769812619509894),(1422,572010485298741280),(1423,140200686051494),(1424,12147826821),(1425,8855473099851636269140),(1426,12101573076290526912520),(1427,12544263398417475207174),(1428,127005875159175),(1429,8191340761509778399374),(1430,7674638256168252801159),(1431,13208364209916567396390),(1432,140203907539137),(1433,7748766888976957276835357435682910),(1434,140202632265839),(1435,572010485097414688),(1436,72846082459336082153635976),(1437,136904230862944),(1438,1400689311288639550),(1439,6494006103054195196039),(1440,154488967798816),(1441,12752183431),(1442,1153054008711331997),(1443,17114259609),(1444,1153054008711422112),(1445,1396149973036507155),(1446,14429986999),(1447,136353871831094),(1448,1585336894333083680),(1449,88514981232656),(1450,136354408882380),(1451,193520556679200),(1453,62870636594536924620849285),(1454,14094708658021262041135),(1455,53199119357155448965939336),(1456,3657466509564609364549745593785629328673931268),(1457,3456759802610970293228846808983953707041439748),(1458,3137817),(1459,886432171481282662989499785299),(1460,140203907670241),(1461,136353871487108),(1462,1720444884831576111),(1463,32039153918684608174850087),(1464,1153061705292841117),(1465,2150158273491163044391430960373764),(1466,1148550409084076189),(1467,1004420927289540672),(1468,1657456611449176144),(1469,193522570109007),(1470,122416283404802379166720006),(1471,8855419053362740609158),(1472,7159948112750666827515162131636233),(1473,8855365009064546492550),(1474,12101532540045589946385),(1475,56826646987983072070380302455355416580),(1476,972895727079120967),(1477,67798375979969928268801065987965812802),(1478,1720444884026376251),(1479,8892262985418631422092),(1480,140203907596481),(1481,106113677860960),(1482,186923084324932),(1483,9150557956290641444996),(1484,702640713217089569),(1485,9408924972108614082722),(1486,229255758520405),(1487,2576128490155799620174094440783916),(1488,7261652348774667755357265938145318),(1489,118209782268051),(1491,8265109703064537825376),(1492,122408425186410819356295234),(1493,119688342092277903713206338),(1494,1121514517668503687),(1495,17114521783),(1496,1585336895406874711),(1497,122060220317767),(1498,1657456611449176161),(1499,99516809420933),(1501,25502253147),(1502,1121523315171057833),(1503,3579091735399373209620),(1505,32040297616812779986280454),(1507,4686022494356415168544),(1510,8486430124843791212694),(1512,1044962121572753543),(1513,1144046262788145329),(1514,125351909523523),(1515,229254953082957),(1518,1477237858758156356),(1520,193521630584926),(1521,1585320401456799761),(1522,9445881505701805949078),(1523,4685981960860727042128),(1524,9482747976646218530880),(1525,92369245626500),(1526,1589817399853654021),(1527,1121515609998917656),(1529,3579091736498884837398),(1530,8302007697010741919892),(1531,945851479941213921694813511790),(1532,122060287959223),(1533,4649056923323908587559),(1535,1035946675980648582),(1536,118757524643975),(1538,26297272802364132197343252),(1539,1148550409084076185),(1540,314468810017979606455774879790),(1541,1121527164670107745),(1542,5903665252851260727429),(1543,100616589467780),(1545,1540287703718486038),(1546,9445881502955711504567),(1548,67103352950414751847989380),(1550,1013428674756812935),(1551,140754602696864),(1552,140754602696861),(1553,869299194170720401),(1554,1148554809076883646),(1555,12101573076290526978065),(1556,572019281996030039),(1557,1121528813870391449),(1558,127558852722851),(1559,436899197472735254),(1561,140202162692249),(1562,127005875314838),(1563,1116979029519540358),(1564,186922681139219),(1565,7969754636151019479173),(1566,140204444467393),(1568,572016532814282784),(1570,8264952076524132671509),(1571,572017632325910560),(1572,14093884482798926438455),(1573,1121528813937500376),(1576,972883632652992660),(1577,1153061708313141438),(1578,30830043577577798159613956),(1581,118761685901462),(1583,1121518367436087446),(1584,761192459732680849),(1585,99516809453721),(1586,614085967227608350223638904980),(1588,1040457421293019305),(1589,13577312605488242237457),(1591,6287858970060813434039046880198678),(1592,119860593524904),(1593,15385134050509878386741),(1596,136355548766289),(1598,127006345191593),(1599,4169432588350617026568),(1600,421971072473048146018337963683278921867286),(1601,14093884491596093464663),(1605,4686022490505305563183),(1607,14094316844858177626215),(1609,1720444884026662999),(1613,8892371081156141301896),(1615,1153058409375604949),(1616,140204444623079),(1617,1153058409375604951),(1618,13577312605488242499632),(1622,2211045120615058287348242096439340),(1623,1044931881915957381),(1624,7822122094977765023765),(1625,954848886466486293),(1627,1008906931979452512),(1629,11437373172956055117849),(1631,7969961801733610045587),(1632,208915733028965),(1634,229254953082962),(1635,1720444884228038718),(1637,7969961814378463568008),(1638,13208422760010325221414),(1639,9187491977934352736390),(1640,968361891083747464),(1643,990879889489084549),(1645,11806353092076257017881),(1651,10773281382950808887300),(1652,1396207697866973237),(1654,1531279404482338836),(1655,945897415875457571913424764975),(1656,8302030241949530955840),(1659,14093884496544365289527),(1665,106115154411670),(1666,227056332455986),(1668,7305658333200229924999),(1669,210015244501051),(1670,1035923583082487951),(1672,869283249036984348),(1674,12953510041),(1675,104465886920839),(1681,9445881489758484709536),(1683,106113677393948),(1684,123155772080181),(1685,69519950026403262925840521),(1692,1540278906819895303),(1693,13134550211474074664996),(1694,8855247886883912065045),(1695,810733705034899477),(1698,88520953921552),(1700,9408852893622244491421),(1703,6494042131851214160008),(1705,8264848494286016135264),(1706,783720904035377307),(1707,1148541614937350327),(1708,105015642783906),(1712,1153061707239252167),(1716,15089819494548301324294),(1721,549700692219197857197966205078),(1723,1085491218207809693),(1725,1013415480079679516),(1727,126045569787484474801012786),(1728,32038895686787773938122796),(1733,16644276289),(1737,15033172020),(1738,136351724003460),(1739,100616857993366),(1747,1116978479696093205),(1749,9187491944945446731924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210c206853b058d 0x20d4423842910fa 0x20ec2e78309007e 0x20e40b18837089e) (w 0x20ba01fc5cd056a 0xfe01f80fb05f6 0x10d4224802301a1 0x1d944bb89f51276)) (q (w 0x2bb412389b70ec6 0xdfc1bc837d021e 0xcfc17d8a63105a 0x20bc2f184a7014e) (w 0xad441c812901f6 0x20dc23988350852 0x20b2011c03f08da 0x194c42340d1977a))) (q (q (w 0x11cc41b88350046 0x1ca011c03f08da 0xc2c05a8091067a 0x80c3fc8c2f060e) (w 0x6bc41882c501fa 0x3ec41782b51072 0x2d6068880e80e7 0x1e5c650884300e6)) (q (w 0x14bc05a4073906e 0x1e5c41b8073108e 0x3ec41782b51072 0x24fc0898c0a80e7) (w 0x136c42186ff0a82 0xad441c81af14c6 0x2d5a05ac0fb105e 0x32bc39840d18e02)))) (q (q (q (w 0x8546cb8ba30542 0x44e2a087df0246 0x2f5c0b1c6330755 0x33dc3b587630cc6) (w 0x6bc418883f105a 0x3ec41782b51072 0x44c40742038bc6 0x302c2ba82030432)) (q (w 0x6bc55988430a82 0x12a441a80fb105e 0xfc23280b50946 0x299c15a88390f2e) (w 0x31a205ac073108e 0x336a089cc3508aa 0x223433e82890616 0x1aec17c8bed04a2))) (q (q (w 0x6bc51e82ed0e16 0x203c089882d04a3 0x32844218ab31076 0x1cc2328835016a) (w 0x6bc01f8831107e 0x20bc15a88390f2e 0x2acc41a407381f6 0x20e40d7803f08ca)) (q (w 0x2d607d882f056a 0x99433086b91421 0x20c441682030c66 0x20bc15a8839035e) (w 0x8c039411381f6 0x15cc04a8a4280e7 0x216c2ee85db15f2 0x48c16c8d590662))))) (q (q (q (q (w 0x2f5c06842038bde 0x80c089803881a3 0x127c25484a30756 0x2acc42180d102fa) (w 0x20fc3ef843308f2 0x1e5c0d7803f1062 0x20bc15a88390046 0x1cc41e883b01f6)) (q (w 0xdec536403994ee 0x28fc13541138802 0x1b1c38e870502fb 0x10c436442038d82) (w 0x19ec02d85d91172 0x20fc3678203074a 0x14dc08984f11062 0x20e407d882f035e))) (q (q (w 0x159c1d94203856a 0x10bc4c24257880e 0x19c410142a18942 0x20fc08982570756) (w 0xa8429b84f11062 0x20e407d882f035e 0x2e044ff4203856a 0x1fe420084db01fa)) (q (w 0x95e29b84f1094a 0x245c39186ff02f9 0x10341ed417d8dda 0x5f436e85d913fe) (w 0x95c1d586cf01ee 0xa84101836306d2 0x20e40d78831107e 0x14dc07d882f056a)))) (q (q (q (w 0x20f401187970e9e 0x25dc40240f780e6 0x155c315870100b6 0xab40ff417d835e) (w 0x103c3b9880f0a96 0x181c089817d07fe 0x20d4421865701a2 0x3dc41b8465016a)) (q (w 0xfc41f8039108e 0x20e40118797035e 0x14dc07d882f056a 0x1734039883d1076) (w 0xeac2b58bba8047 0x316c5e640398e5a 0x984132851e807f 0x13641e185ec80e7))) (q (q (w 0xe63418038816b 0xea207bc045043d 0x3e454240fb80be 0x8e01188448227) (w 0x320bec3f70fd5 0x26c1e7842507da 0x3604380650142 0x22f20ffc6150691)) (q (w 0x175401142038ba2 0xa86247869a84af 0xa5c151894b1559 0xa8e2db80fe852f) (w 0x114215ac10701fd 0x36c07f42c781fa 0x34145fd40db81d6 0x32ec17e86c5059e)))))) (q (q (q (q (q (w 0x1a9421482b301fa 0x32449d86db0dca 0x87e13c821e860f 0x206c40883071031) (w 0x17244be4279903a 0x3241118ab70cb6 0xc260dc87b88447 0x1222185c4a715bd)) (q (w 0x98c1394331896e 0xc4c1348583040a 0x74424884e884c7 0x147456382b484d3) (w 0x3fa139c2c303ee 0x32c208ec125023a 0x26aa092c02314ca 0x175c01142b585de))) (q (q (w 0x7f60fe8bb6867b 0x62c4ae84291165 0x1440cc4379881a 0xf0e506843c8767) (w 0x17821e7c3ef0849 0x40413f84550bf6 0x1d1c2948c3507ea 0x9fe10a854505ae)) (q (w 0x21d44348a3110d9 0x291422642d790e2 0x2bf427b848a87b7 0xfbe53487e887db) (w 0x59429d83f594be 0x3ba0b2c55d08da 0x10a4077c55d0a76 0x5960b2885107ef)))) (q (q (q (w 0x21540b285cf109d 0x9fc42e85d10b9a 0xbfc57a87bc82cb 0x324c1f988508803) (w 0x15d46608751127e 0x21844298c0b109e 0xdac30586170b9e 0x21742e688550a8a)) (q (w 0x8a0b2c16504fe 0x11262e8843185ea 0x9fc0b2844b9092 0x9fe1c2891482cb) (w 0x2042227c9a71925 0x1744011445582ca 0x59468a881288af 0x5943ca84550892))) (q (q (w 0x122623a87948907 0x14ec208837313cd 0xd3c3cf82850ee2 0x24c409861703a2) (w 0x115440f855d05ea 0x120c06485cd02ca 0x120e22b816509a6 0xfbe2ae83ef102d)) (q (w 0x12de2e8853f0045 0x59441381650906 0x47608e82a28907 0x1b3a151c165104d) (w 0x2dc09685d90ff2 0x18ec24f893c825b 0x1734269881f0316 0x62e151845502ca))))) (q (q (q (q (w 0x1fa4077836513c9 0x131e3d384558aba 0x1c02265c3211a2d 0xaf45d881db1afe) (w 0x10a41ee837906fe 0xaf62f188b3094e 0xde62e783f71031 0x5942e6881f1036)) (q (w 0x120c40e818b0546 0x1d84557416582ca 0x150440e82f510d6 0x62e22b885302ca) (w 0x333c1d68417148d 0x184c2a085cd0a4e 0x227a151c1651632 0x123400541418282))) (q (q (w 0x127c275853f0926 0x2534482819d0846 0x1b6c3318917026e 0x206c0648ced0dca) (w 0x2ef40a0881f0f2a 0x2c6415184690b16 0x17342e880231856 0x1407986130b9e)) (q (w 0xa54093448382ca 0x59424188110ef2 0x1ef2003c005000e 0x7144a8412785fe) (w 0x59430987e10896 0x40460742958316 0x1c14a8b1908d2 0x33b2003c18b02ca)))) (q (q (q (w 0x1e5440f80c914b6 0xc142f185751036 0x2ca416c882b0546 0x32842348141186a) (w 0x1c10e85cd1632 0x62c2e880230b9e 0xbd4424400782ca 0xaac20041018046)) (q (w 0x1c01188110202 0x17440c581650c26 0xbfc44d87bc800f 0x59430a85d10046) (w 0x40622588110fc2 0x150408087610bc1 0x1d7c649418b82ca 0x32443c88691276))) (q (q (w 0x1354526421d85ea 0xa560b28541000e 0x3454151c2f51025 0x4042e88023052a) (w 0x27cc54e42958316 0x3241b287b910ca 0xbfc14c819d103e 0x79c40c82a30f2a)) (q (w 0x17342f0846d1306 0x150408085d10046 0xa540b285cf0316 0x79e5de81008317) (w 0x8642d68caf06b9 0x5942a08c0b0e8e 0x4045d1818b000e 0x1f944098ac103ce))))))) (q (q (q (q (q (q (w 0x1e0b2818b0c2a 0x1a080c5d10c79 0xc1a003c45705ea 0x744163416585ea) (w 0x1a8c17a88790c2e 0x32417f82e90fae 0x62e23a87b301fa 0x29ac01182ab125d)) (q (w 0x173446c80ef11e6 0x11e42ed80230852 0x1c2e880230316 0x250a0c5c8bf0866) (w 0x178446c80ef05ea 0x79e2a284290b9a 0x8a10cc61706d5 0x17440c588bf03ce))) (q (q (w 0x79e24281728317 0x24aa0c5c18b1055 0xa56466818b07e6 0xfd214cc4690431) (w 0x173446c853b0aba 0xa5423687b30192 0x62c17a88790532 0x7841a742959056)) (q (w 0x18fc4d281e9046a 0x32452f86e50cc6 0x2abc46c846d0f66 0x62c30a82ab0b9a) (w 0x23cc5358545000e 0x1f6422b882b052a 0x243c49189e88317 0x3b416141e18aba)))) (q (q (q (w 0x1dbc5b040ed8046 0xd8c48d89170d8e 0x4ec39f86590cbe 0xb1409a87f9185e) (w 0x4145c3429581fa 0x4dc48e8748820b 0x4d433f812d0cee 0x3f43fc82b3058a)) (q (w 0xc1c4d7412d80b6 0xa8e00385d10046 0xacc07e86a3097d 0x2c4068370858f) (w 0xa8e17a82a286bb 0x115a1b8c5cf1155 0x198416342a38546 0x226c3e243f58b0e))) (q (q (w 0xcec18388a707ea 0xc1c0ce8d22860f 0x182c2e885cf0046 0x14240c58aab0546) (w 0x14ec4f542a3800e 0x29f2183c8a30aba 0x13545ce847912a6 0x25dc39d83071276)) (q (w 0x142455587010e0a 0xdac2e685cf0886 0x302c2ba85d10c16 0x86c26c43078a8a) (w 0x1eba183c307081a 0x182c65083071292 0x21d2183c5091556 0x8c65083f585ea))))) (q (q (q (q (w 0x1e82200c3070ba2 0x133c4ef444b8b9e 0x121617e82b48907 0x14ec22785751815) (w 0x228c25fc55d081a 0x252430a83710b9a 0x227c183818b0fda 0x1e842a289d51142)) (q (w 0x32fa1b8c44910ce 0x30ec5e886d70c3a 0x7241b8854508da 0xdc622488670f42) (w 0x13662e882ff0045 0xdc62e783710f8a 0x13ae18380a70315 0x142e1b880070f46))) (q (q (w 0x13ae1b884eb000d 0x1574660853b13c9 0x22cc288c0ef06ca 0x1f1a28ac18b0b9a) (w 0x254c011851d85fe 0x13ac28a860b0ba2 0x142c2a287b506e2 0xc1c65088ba89d7)) (q (w 0x1e3c28e430789d6 0x174430a82ab0046 0xc1c0c580a71176 0xdc4003850b09d6) (w 0x1e8c4ea88b0860f 0x1854155834e89d7 0x15144ea8b931192 0x2bd43c380228a17)))) (q (q (q (w 0x1ebc30b85d10556 0xc7a285c50b0f4a 0x1ed43d2831f8c2e 0x231451845158a8a) (w 0x27542858371044a 0x13ac2e685450a2a 0x2742112c545060e 0x30ec60e80ff020e)) (q (w 0x11d461587d30396 0x174401182ff0c6a 0xc1e1128641044a 0x167c22485cd05ad) (w 0xb5e1128371060e 0x62c20080ef1469 0x1c2148449014e 0xb5e16b8371044a))) (q (q (w 0xb5c2e8843110d1 0xec0314225844a 0x18ac4c0842d0036 0x24ea00dc32b1512) (w 0xbd44bb8ac51412 0xb1409a8c490ec6 0x14ec263403b8852 0x17e450184e480c7)) (q (w 0x116422f849f01e6 0x3cc23042d7861a 0x2f4c2928b16860f 0xfcc3d3432b8b36) (w 0x18c3d344018f5e 0x18e2e687af06e2 0xaac0118a550f0d 0x1e6c03185d10c2a)))))) (q (q (q (q (q (w 0x25dc54040638892 0x17d408887630296 0x24b40c84431860a 0x52c03886f3015a) (w 0x15d4218814f162a 0x127c623819d0222 0x15d41b2811108ba 0x3284436818b0bc6)) (q (w 0x2f442e68371155e 0x894031846d1816 0x9f2056c4490a8a 0xfcc43a41918656) (w 0x2b40c8860b10da 0x17842e883711816 0x11b440184490b9a 0x2b6112854500c6))) (q (q (w 0x21aa13ec53b03c1 0x18c0568449131e 0x2e9c0a5432b844a 0x1f246888d531876) (w 0x2b4195829905fe 0x11b42e8802317a2 0x18e2a2822500c6 0x2c943b840ad903a)) (q (w 0x3cc4b3873900ae 0xdcc34e86c308a2 0xd942cf80930676 0x2c9413e86c2844b) (w 0x24c30b87390ee2 0x54402b83650b3e 0x14cc0eb82250166 0x185c2e880230bc2)))) (q (q (q (w 0x18c0568795000e 0x18c58c8826844b 0x2b424480ad044a 0x76c59340ad80c6) (w 0x4d44bb8c7306b2 0x18c53941db858a 0x18c26940ad815a 0x3ba056c0ad044b)) (q (w 0x1d5c38a84fd0b8a 0x18c056810084fb 0xcae0318812815b 0x207a1acc8810045) (w 0x2abc2e6882707e6 0x2064056806308da 0x206a1b8c0630b9e 0x20621b9c37100c6))) (q (q (w 0x1c650818b014e 0xdcc23980ad00c6 0x10c403188268863 0xfdc03188188863) (w 0xcac218847306e6 0x12263058c1e86e7 0x228c15e81bf0316 0x10c42e8802306e6)) (q (w 0x1c16281350a12 0xcac2398371015a 0xfdc40f40ad8b9a 0xdc4031881b104e) (w 0x2b41128aaf0b9a 0xbd403187950656 0xd9440c406388ae 0x8960d48980815b))))) (q (q (q (q (w 0xaf60458337032d 0x2dfa195c4d10bf9 0x12c424683718022 0x541b843738926) (w 0x157413e8cc086e3 0x5d403a842684fb 0x21a20bac0051706 0x1a9a213c86b08d2)) (q (w 0x311c2fb857d003e 0x128c1d5401f8bc6 0x17b42b2801f0952 0x248c49f86330486) (w 0x1c0437f866312ee 0xb1409a84df0e16 0x94200fc5e3081a 0x136a128c2c5026a))) (q (q (w 0x1c042ec85231756 0x3d4203839f0e2e 0x21944c086e112ee 0xb1409a8a5f109a) (w 0x14ec1f7439f86ca 0x10c62be809087df 0x1da42f682410be9 0x178c16281350eb6)) (q (w 0x1b6c49f89c7047a 0x906143867c847b 0x17c56a869102d1 0x1a8c3308138891b) (w 0x1236062848c8927 0x2062258c1c50561 0x200c0c842198432 0x13960dc8a94898f)))) (q (q (q (w 0x32b2275c361173d 0x17d42f684a30626 0x62c2f18b7b1316 0x4d46058ca10aea) (w 0x24e227ec007058a 0x10ac3678b9f111a 0x2dec2f685cb0ace 0x1a9416281350bc6)) (q (w 0x271c3ad89770e02 0x26940f582b302d2 0x32452f86e50c7e 0x24fc43884fc8a17) (w 0x1d6c4bb87010db6 0xbbc4d281eb138e 0xbd452f86e50c7e 0x115c00380630192))) (q (q (w 0x1b3407744fd8a8a 0x271c3ad84fd10ea 0x1734436881314be 0x115c03180c905ea) (w 0x209a077c449135e 0x207c40c83f3155e 0x182c26344fd8b9e 0x15141b58aaf1816)) (q (w 0xdae22b82bb09fa 0xbf421e86ad09d5 0x25dc16281350192 0x6e40cb44c79246) (w 0x128c26387c51366 0x1dac2fa898b060a 0x131e2f1869d0d4a 0x8042638307059d)))))))) (q (q (q (q (q (q (q (w 0x26741fc83fb0a5a 0xaec094819107b2 0x15d43da84d50566 0x173c22b8063000e) (w 0x302c2a2818b06d6 0xb7c1cf41918a8a 0xaec09287c50f96 0x64430a82ab14aa)) (q (w 0x18c22b818b0b9e 0x1f6c2724191800e 0x209c288881e85bf 0x64429f82df1032) (w 0x1be42e784570316 0x4f40308b528323 0x642183c33b033a 0x3be26c80ef0b9a))) (q (q (w 0x2c3c158885918e1 0x1ee430b846903a2 0x14444644191903a 0x226c30586150316) (w 0xa643da87c91182 0x6462e681910a8a 0x64414cc5cf1141 0x173c234821886d7)) (q (w 0x1efa0c8c19106d6 0xdae22b821985ea 0xbd46788d7b09d1 0x115c30984bd10b2) (w 0x21d21cfc36b08d2 0xbd443688670a22 0xe7e0c88457073e 0x9fc65083730dcd)))) (q (q (q (w 0xdac234839f0316 0x21aa13fc5cf0322 0x9fc320436b85ea 0x136407785cd0322) (w 0x1fc444d881a81df 0x3bc30b84d90f8e 0x6460778457136a 0x115c17a84e510d1)) (q (w 0x3bc26c87c70fe2 0x62c2888a4084ff 0x1734459827f1176 0x1044f1437381de) (w 0x16c09d88330cb2 0x994340439f81f2 0xbf417785a30b56 0xfe62ae86a10e76))) (q (q (w 0x17344598ab31481 0x644458827f1176 0x182c39c427f81de 0x6b4434877f07f7) (w 0x22c43f8827f035e 0xdcc07780630322 0x1234096829481df 0x4b607e8c2f0566)) (q (w 0x1544411844f0545 0x1c020c8c0ef00c6 0x14ec1b18a3d03c2 0x14240c8812c83c3) (w 0x15740778457000e 0x18c0f0840d0a76 0xbd418f8870825b 0x646462882308ae))))) (q (q (q (q (w 0x246c16782671785 0x2dc48f81370cb2 0x1212000c2b30002 0x34e41cf87ff0806) (w 0xb3c1338bbb18aa 0x248c48d89171976 0x4d432d8659121e 0x14ec2ae80fd058a)) (q (w 0xe6a0f0c2b3091a 0x1d2434e83f9121e 0xafc2d2862f0ce6 0x78409d813700b6) (w 0x64417e82ef0002 0x142429d848d025a 0x3f415982c5026a 0x24c003806301de))) (q (q (w 0x4b62ae84570b3e 0xa8c1de84a712c9 0x3bc03180070a8a 0x646096840d14e6) (w 0x78617a831f10d9 0x64453985cd1182 0x4b422b859f0126 0xee41828abc825b)) (q (w 0x207c43687830546 0x1c0d781ad0b9a 0x64603180ef025a 0x167c04981e108ad) (w 0x6460c8881f1182 0x78606482e9058d 0xa8a0c8c5cd0321 0x9fe0778063097e)))) (q (q (q (w 0x23142e780251141 0xa560c8853b01de 0x10a4282869d08a1 0x24c18f437381fa) (w 0x294a14ac2950b3e 0x115c077829507ee 0x64413f85cf0322 0x6441bc80ee84ff)) (q (w 0xdcc40c427f84fe 0x115c031800708de 0xa5630b854501de 0x151422489091025) (w 0xf241b8437384fe 0xf1427783bf0882 0x2cc06488190922 0x19641b482e686f3))) (q (q (w 0x107c3b8894d0e9a 0x13bc1df849f06e2 0x3f42488269078a 0x2062173c53b0b3e) (w 0xde417380ad04fa 0xdcc0c582ff0f72 0x115c2848617052a 0x4b40ce859f000e)) (q (w 0x14ec2ae806301de 0x151422488130322 0xfec0c540ad84fe 0x20740d6877109f6) (w 0x15142248813015a 0x4b42cf809304fe 0x2b60c8806301de 0x18c09485451499)))))) (q (q (q (q (q (w 0x209a096c0ef0886 0x64605685410a8a 0x209c4e28abd0f11 0x2b400380fd10ea) (w 0x4b213ec0ef00c6 0x28a43a4412d8c2a 0x3f402f805b06aa 0x15d41ec8b1a84ff)) (q (w 0x324c5c58201052b 0xdc1bf876914a2 0x19f41aa8a71144e 0xb1409a85090d06) (w 0xc4c18880fd0886 0x178c3a880b50772 0x2dc1de86ff094e 0x9fc09c42e7818a))) (q (q (w 0x129c07e850905ce 0x192c339867d0cb2 0xc4c15983bd05fa 0x21c413fc3b90622) (w 0x208c13f42e78a5e 0x196413e82e7025a 0xee41828191077a 0x1c22b84d50a5e)) (q (w 0x9f605680ef00c6 0x198c37489c70729 0x10a436986d10b96 0x154c2e788a70192) (w 0x115c00380fd0566 0x96a13fc06301de 0x108c2de80a30b9a 0x18c40c877d055a)))) (q (q (q (w 0x96e02b86130b9e 0xc4c173c2fd1785 0x1a8c65d82cf0622 0x16c0ce825b05d2) (w 0xacc2848139026e 0x3bc22b800701fa 0x96e2f1827f00c6 0xda64338d771031)) (q (w 0x96c064812505ea 0x62c03184570576 0xda43e241258b9e 0x34e425681da84b7) (w 0x3242148825120a 0x245c17f896304b6 0x196c32c89771236 0x115c28485cf024a))) (q (q (w 0x9fc031800701fa 0x1e077818b0bc6 0x1c1b5812d1039 0x1e0c5827d08ae) (w 0x3bc2218c2d063d 0x1c464882707ea 0x62c13e80ad08ae 0xa8c41340078322)) (q (w 0x3bc03180070bde 0x18e0038ca1015a 0x21d2077cca1000d 0x111441382f51a92) (w 0x2b403180ef1192 0x14240038aab08ae 0x11646b085a6800f 0x12f445940638976))))) (q (q (q (q (w 0x46c09086f2815b 0x15840f585b481df 0x17342a641258516 0x11d4096c0070bc2) (w 0x64624f8b908317 0x20aa0edc2df096d 0x1dc454e82850666 0x1f6c39c8a551842)) (q (w 0x76c41380071042 0x2724408425b8c2e 0x96c4c387dd157e 0x185c0ed818b0f2a) (w 0x134c003882106fa 0x76c234812c8317 0x4b60c5881b0c2e 0x30e21480c3033d))) (q (q (w 0x2c9a0c5ca1f1521 0x1cc18183810192 0x18dc14781a3046e 0x1cec3838ca509be) (w 0x1d9c3b489770e42 0x15942bb87630eca 0x62c254853917ce 0x2d344084073881a)) (q (w 0x1aa40398cc7173e 0x12a42518ba90d16 0x2f9c2b285630316 0x119423688190f2a) (w 0x30a429c840d1036 0x208419d8823102a 0x209c096881d000e 0x158c1b7407383b6)))) (q (q (q (w 0x15ec147419f8aba 0x1afc0cf85a30b56 0x1b742ec86230d12 0x245c4fd873b0602) (w 0x1c14030805f00b6 0x137c63f86ff0e06 0x67e1be840d0346 0x206c0cf8c210f71)) (q (w 0x11cc2328ad30f2a 0x208419d88151032 0x20740ed8827000e 0x1cc415860b025a) (w 0x1cc10d882a833f 0x1c41084290dde 0x4b440e81db104e 0x2d041834237833e))) (q (q (w 0x3241948349033a 0x209c2e8802305fe 0x11b43ca819f0c16 0x1cc41582371036) (w 0x1ce0ed812d103a 0x67e317866f0499 0x1c2c5f680f50c7e 0x137c55987550b7e)) (q (w 0x8de15980c9081a 0x10ac3ac840b02c1 0x10da0b0c6df0bda 0x1d8c20589770856) (w 0x158c5d48a910316 0x192c343828f02c2 0x178c64586830d02 0x9e437c882b0aee))))))) (q (q (q (q (q (q (w 0xcec4118815058a 0x32421980071042 0x76c41382ef05fa 0x308a0b0c12d103a) (w 0x58440883211536 0x1ee422b87710fb6 0x4b440e81a3035a 0xd240538ab082c3)) (q (w 0x43c0c2881b1022 0x54401381730222 0x4b440e80dd162a 0x20aa013c19d00e6) (w 0x52c05985a1160a 0xbfc3dc802717d6 0x4b440e85d10046 0x1cc0ce81db104e))) (q (q (w 0x206a0c2c1610f2a 0x122c023818508be 0x266c0ce814b01a6 0x1cc3dc802717d6) (w 0xcec2e8802305fe 0x76c41381610f2a 0x5863058a4a804f 0x44403585711831)) (q (w 0x6160038c010c4e 0x2a9a00fc237003d 0x7c52e8811050a 0x6143ca8539081a) (w 0x178c5e3849f15ae 0x20540b0882b0aee 0x1c41087db1046 0x20740ed882700e6)))) (q (q (q (w 0x329200fc027025a 0xc141a28539050a 0x20844158577198e 0x1cec37f893f000e) (w 0x1dc420984df0e0a 0x4b440e8027003e 0x7e24481db104e 0x174401182ff0611)) (q (w 0x1c6a00fc4d3003e 0x2f1a013c36d03da 0x44462840738b82 0x7341578724825b) (w 0x133c08d862482c3 0x2c1a08dc1b90652 0xf3c302418589a2 0x17c062813883b7))) (q (q (w 0x96e10282d0846f 0x9e610282070809 0x18e404d80470129 0x402023c17d00f2) (w 0x37c011401f803e 0x66c0b68198812b 0xedc26283d481bf 0x5b60f980228203)) (q (w 0x8a0cdc8fd0045 0xb0c01140e781ce 0x9f6480802283e7 0x8a074c0e90045) (w 0x35401140d981b2 0x38e071802281ab 0x8a0fbc1f70045 0x2c84011427f93b6))))) (q (q (q (q (w 0xa8e5038022851f 0x8a0fcc1f90045 0x193401142c39016 0xc0e15d87fa85bf) (w 0x34fa183c2bb1889 0xaec69e43098576 0xc7e53d80228577 0x8a199c3e70045)) (q (w 0x1f04011436998c6 0xdb61f5802286d7 0x8a139c2730045 0x7f401142038406) (w 0x8e442802283fb 0xdbe45680071149 0x17d448183e5095d 0x12541b843738bc6))) (q (q (w 0x124c1674379891e 0x21c0ab83ae872b 0x6140cc81950e86 0x24c19a8d950be2) (w 0xe6e0dd8a128127 0x245c36589910899 0x2c045af439f927e 0x235a1dec23f0f16)) (q (w 0x8b21dfc97714be 0x22621e7c2351a56 0x53c0a8811501c6 0x179a1c4c2c30712) (w 0x102449f8931171a 0x1c44144828b0806 0xd9449283751222 0xa2e2bb853709e2)))) (q (q (q (w 0x33321bac4491179 0x15dc35087e30e46 0x22f21eac30d145a 0xdd443443d98b9a) (w 0x14e42ae83a686eb 0xa340d880f0874f 0xf961d3889e81e3 0xdd21f3c7171a75)) (q (w 0x7a426e43eb9a2a 0x1c5c56585011176 0xd9429b8a5f0dc2 0xfe600388b509e2) (w 0xf3a1fdc2ab0f1d 0x51c38b85bb0d7a 0x33421e83f90dc2 0x18542a583fb0f8e))) (q (q (w 0xe9c45d82030556 0x4a45f783650a6e 0x22d445984f106ea 0xf920a3c8bd000e) (w 0x22cc00388b50b9e 0xf640a3849b1176 0x206c45e837507d6 0x9ec6868198828f)) (q (w 0xc84101c10f05aa 0x7160e28ae284f7 0x311a153c60f054d 0x16fa16ac4a70aee) (w 0x7c414437587fe 0x19408a8148803f 0x2b9c37a839080cb 0x101c1d043cf88d2)))))) (q (q (q (q (q (w 0x98466643a186c2 0xedc1e7426196da 0xdc59343b7800e 0xbc1e881e6879f) (w 0x256c59341e78932 0x17046478b6687a3 0x6a454743d98aee 0xa46148801e87cb)) (q (w 0x1e821f5cc131179 0x7ca184ccb30612 0xf6421b43f983ee 0x1c644e3881687b3) (w 0x1e2c630801e8807 0xc5e18b8502880b 0xd9429b83e70dc1 0x2f4400f43e794be))) (q (q (w 0x9dc50a440b8a66 0x9de189891b127e 0x7c03680671131 0x112663e801e8827) (w 0x9740fac1f5003d 0x113e2a3801e889b 0x1bf210ac215003d 0x14dc49244518976)) (q (w 0x3d407c862288e7 0x121431f85b8890b 0x4d426f85bf0e16 0x5ea244c0c9058a) (w 0x75c0ee41e783ce 0x1c400f41dd88d6 0x1ce0398bbe80e3 0x7a245c9a70be9)))) (q (q (q (w 0x2c4c0a644938a86 0x38c0964499822a 0x7de0fb801e825b 0x7a11ac235003d) (w 0x11b446544af87f2 0x7a096c147025a 0x51c071812d03ba 0x77622b8898825b)) (q (w 0x12de23581d70586 0x364a25fc16d003d 0x4b60a3812d096e 0x53c25bc069003d) (w 0x131e2a4801e898b 0x2f4a269c217003d 0x14c402a83431a46 0x85c64d800f0456))) (q (q (w 0x51c5d688ca80ab 0x11ac2624217825a 0x4b408a821703ae 0xc3fe412d828e) (w 0x131654186e0842f 0x21c00683430331 0x13660df8cd0801b 0xcca006c1d30019)) (q (w 0x74e094836d012a 0x23d4199c51111ad 0xdb619e8457115a 0x1a658a806901fd) (w 0x6fc08886270586 0x51c1b688f108da 0xbc416642c384ae 0x2384597889508e6))))) (q (q (q (q (w 0x80438e893f0e2e 0x1b8402980550a66 0x226413f822b0db6 0x2cc06a814514be) (w 0x91c0b681fd03e6 0xc741a282dd060a 0xcf445688090252 0x235c08881bf0712)) (q (w 0x23d40e987d504ae 0x51c16182ab08ae 0x3439c4053825a 0xd942078980801b) (w 0x42c08a889880ab 0x263438a8358822b 0x14e029801e825b 0x7a0e9c22b003d))) (q (q (w 0x102c47041fd8422 0x1a52108c7ad0a6e 0x115c404822b837e 0x1d5c2ae87e8848f) (w 0x235c1f48365025a 0x343c5412d91e2 0x2f8426f849f034e 0x23c4206880909aa)) (q (w 0x95c096400d8faa 0x91c22b833d115a 0x38c257405380a6 0x69e24c8146825b) (w 0x7cc46b81e90421 0x23fc380801f03f2 0x22b443b810d0f16 0x69c23588cb08ce)))) (q (q (q (w 0xb720d3c053028e 0xcf40b682730556 0x7cc0f280530886 0x57c4d141f9803e) (w 0x2b1c4a582dd01fe 0x7cc0f2816d07f2 0x2a540fc415f803e 0x6fc0af81f303ca)) (q (w 0x7cc0f2815f038a 0x5b612b83e882bf 0x796591884106dd 0x7a0fcc8e9009d) (w 0x348c00f404f809e 0x26a2123c6110423 0xc123427388ae 0x13a123c1d70252))) (q (q (w 0x23b402989d50a66 0x57c139824711ea 0x9ce3bc801e848f 0x9fe45588e5009d) (w 0x9fc161c49b003d 0x14c4ea84750a66 0x23c2073c15f01ce 0x4a400180e7038a)) (q (w 0x12ac256823c81cf 0x15dc42f82c90ea6 0x14c0af89a90852 0x115c68a824701ce) (w 0x115c4d4815e81cf 0x1cec5da804e848f 0x14e42cf893b0dc2 0x9fc462804e84ff))))))))) (q (q (q (q (q (q (q (q (w 0x14c12380b30a72 0x252a027c15f01ce 0x6fc0ffc1ff1692 0x57c0598a3b1192) (w 0x39c12381290006 0x9fe029804f06fa 0x6fc09480030421 0x8440ff88f28423)) (q (w 0x4a4001827f037e 0x28ec47941ff809e 0x7fc30a860b1192 0x57c059804f06fa) (w 0x13e029824701ce 0x3cc44c822b0019 0x1c043a088f5157e 0x38c059893b12ee))) (q (q (w 0xc0af80d5012a 0x13c02982470252 0xe073804f1196 0x360b688090389) (w 0x301a027c3971475 0x232c02788f51736 0x25dc380816d001a 0x2cc40488e11276)) (q (w 0xe029800302be 0x14c00181f9003d 0xbfc001c457048e 0x13e4a9801e801b) (w 0x4a410b800d0f9a 0x1bba029c0070c16 0x39e02984290436 0x182c2e689dd11a9)))) (q (q (q (w 0x309424f8b11003e 0x39c0298329037e 0x17344a987ca81cf 0x182c0948007042e) (w 0x13e02787c882bf 0x1de41b28acb0fa5 0x13c00f895302be 0x182c0948007042e)) (q (w 0x127c47b86e9121e 0x14c073800d187a 0x34543de404f8852 0x39e44d801e80a7) (w 0x14c0948007042e 0x1f5c48387ca80a7 0xb543e9415f8f9a 0x72468887cd0fae))) (q (q (w 0x245c081416d833a 0xf742068a050dfe 0x168405e80cf1852 0x2f62148129094e) (w 0x127c012896f0405 0x23b443086ef0a72 0xc19d80bd17d2 0x14c30a816d0852)) (q (w 0xe205ec007009e 0xbf45bd83d71a16 0x248c40386ff0ed2 0x2c443748917144e) (w 0xdf42f184a71416 0x2f447988df11ca 0xc0038129063a 0x14c30a804f0852))))) (q (q (q (q (w 0x9424f827a8073 0x1c46185390592 0x185c30a88c9118a 0x5b401c8853119a) (w 0x1c02986170c2a 0xe600182ff009e 0x23b429c8025003d 0x238a029c04f1852)) (q (w 0x13c0038053014e 0x139457240538072 0x85c02980a711e6 0xe40278129000e) (w 0x39c3eb40538006 0x85c4668617001a 0x14c0278129000e 0x24ec2788958801b))) (q (q (w 0x10a43e988d5019a 0x2f417f815e817b 0x4a400382171136 0x178c00182b3009e) (w 0xe4029800d1726 0x27542a487790c2e 0xbfc44d87cc801b 0x85c0018617001a)) (q (w 0x2322006c129000e 0x230c27280250a72 0x3469488c5000e 0xc0948007042e) (w 0xb0a006c01f00a6 0x96006814708da 0x444313857100d1 0xe62368007037e)))) (q (q (q (w 0x11b4003810b0ae1 0x51c01c801e809f 0x27ba006c025001a 0x22ac30a800307f6) (w 0x22ba012c01f001a 0x272c45089071572 0x173445180250676 0x27ba029c00d06de)) (q (w 0x14c61488af12a6 0x7c0948007042e 0x341b78003004a 0xe601c814680a7) (w 0x9400f859f00a6 0x1c0f2803880a7 0x9400f85350b3e 0x22841b785cd1146))) (q (q (w 0x3402989ed0c2e 0x7a006c5cf0676 0x19444c40258462 0x44460680950546) (w 0x14e152825c8073 0x24e2032c56317cd 0x115c3d84069967a 0x2072066cb47017b)) (q (w 0x39e3e48cb704fa 0x9f407f860d15dd 0x47c08c801f066a 0x6bc0d0897501ce) (w 0x115c3ea40e7819a 0x33606681a101ce 0x5a073c3350891 0xb6a00bc70f0352)))))) (q (q (q (q (q (w 0x57e0878103808a 0x1e2c04389b9003d 0x57c0e087d5034a 0x1304594898f071a) (w 0x115c3a1415f821e 0x3541d783b50776 0x10120b6c9cd01c6 0x10ec23a87d5034a)) (q (w 0xcec087815f02da 0x22640cd8d9682bf 0x36ac1b589c30206 0x25419d89cd021e) (w 0x6943e4415f82be 0xac1b48b990f02 0x674071814900d6 0x1c3a015c10f02be))) (q (q (w 0x2540a481031386 0x40e4d6801e80d7 0x67403582fb0f91 0x1ae015810f02be) (w 0x1f5423687410f8d 0x5c5948c010f9a 0x3544d08b990fae 0x57c06680b3012a)) (q (w 0x5e0d4802b021e 0x6a416285f3003d 0xae03580170362 0xcf43c5803918c9) (w 0x6c400b84570056 0x43c0af819d00d6 0x35644e7801e802f 0xa3c04e81728057)))) (q (q (q (w 0x6bc05e403980ea 0xe2035c0171b26 0x115c6ca403981d2 0xe6035819d0072) (w 0x1e2a035c0170179 0x1ae03581ab08ae 0x84c00f40398072 0x66c18f8898817b)) (q (w 0x33616c88091ab2 0x2024066802b05b1 0xae01c806b08ae 0xe63ea81a10f61) (w 0xe2035c0bd05b5 0x5e00b802b08ae 0x7a015c1c71819 0x152c00f40bd845e))) (q (q (w 0x43e2668386819b 0x5820afc0eb06b9 0xc9c15341618842 0x6863088c2082db) (w 0x8e20d2c1cd0f3d 0x1c31041c18a9e 0x7e62c18ab483cb 0xfb20ffc54f0e55)) (q (w 0x6e414b4203836e 0x9e06780268423 0x10c2067c26504c1 0x129c09542138afe) (w 0x85e26485f08257 0x7a10dc0c91809 0xa7c00f422b853a 0x8c6154801e845f))))) (q (q (q (q (w 0x7a11cc2ab003d 0xa4c00f4247855a 0x1be037801e84c3 0x7a036c06d003d) (w 0x83c00f406780ce 0x7ee0fd801e841f 0x7a113c227003d 0x8cc00f422d845a)) (q (w 0x607a8000803f 0x14b2119c5cd1131 0xafc52f4265842a 0x244a13dc9770f5a) (w 0x9aa13ec899001a 0x25dc537426b8742 0x11cc48c83a884ff 0x1b8411a871700ae))) (q (q (w 0xf9c52f86c303d2 0x185429b836504fe 0x32417a86f30472 0x3fc066827d0e1a) (w 0x328a147c0070e12 0xa3c36a42938c26 0x226458488990466 0xa3e11c834c8467)) (q (w 0x3342f042978642 0x8cc0ee429d8c26 0x91c0e78b3883bb 0x74160429f80ea) (w 0x2a9a00ec0c50272 0x1b405142a58462 0xcba03bc077045e 0x1f6074817f00fa)))) (q (q (q (w 0x5fe3278c390c5d 0x1c3d4800d10dd 0x4442678280854f 0x85458f42a9836a) (w 0x28cc02882d88557 0x2962028c2650632 0x2a2a132c78b0db2 0x12044ab42ad94fe)) (q (w 0x8241ef80910566 0x146c28c82670082 0x1c742bb8cc714ea 0x153c17782fd127e) (w 0x1bc44e40418bd6 0x99e25b81dc8413 0xb3610a8add06b5 0x2c201fc03f08bd))) (q (q (w 0x45c01f40b182ba 0x57625b8966807f 0x2fdc24f82011741 0x15dc38e893f1666) (w 0x26f45c48a2285ab 0x2a428142f1927e 0x117c62f8377093e 0xc9e29c877a8153)) (q (w 0x77219ac00d0c81 0x6640ab8159011e 0xcd4465408f832a 0x854249801e832b) (w 0x80e1bc8202866b 0x13fa1a6c0670b21 0xd1a0f5c56903d6 0x8d21acc3230472))))))) (q (q (q (q (q (q (w 0x83c0228245097e 0x124c0fe858c808b 0x4400a81dc841f 0x764525400b8016) (w 0x560fa81d28023 0x8b20ecc1d7069d 0x105c0054045808a 0x124c11c8b0d1282)) (q (w 0x2a1adc589096a 0x118c15883c51606 0x1e4117825c8563 0x1bc119435d83ea) (w 0x96411a4233896e 0x92432a425584aa 0xda625f836884b3 0x28403d808906e1))) (q (q (w 0x10641b840899516 0xa02044c089083e 0x23400542818976 0x2400781dc86db) (w 0xda41cc40098026 0x4e19482a8801f 0x32921b4c61112d5 0xdc61a28285166a)) (q (w 0xe1e0e682310689 0x10921c4c1c913e1 0x28c1f8825d079a 0x9ec436438d80f2) (w 0x6560ca87a484f7 0x8ca1cbc1c90689 0x21b2083c151020e 0x8bc05143a187e6)))) (q (q (q (w 0x33421d4c1b700f2 0x34221d7c071038e 0xe2c26980670242 0x22c13082828717) (w 0x22e2ca81fd066e 0x7f615b842d12ad 0x17b2141c0030f4d 0xa0c43641c18382)) (q (w 0x19c03680fe8507 0xfe233803e856f 0x10e024804315c1 0x1260be83b30721) (w 0x9a219bc2bf0279 0x39413e42698c22 0x223c1b680a081cb 0x1c4123827d836e))) (q (q (w 0x9f420d800a86db 0x340a13ec247111e 0x21821c8c22b0246 0xa9643c878d054a) (w 0x7d4029802f0a0d 0x8e41a243b38ada 0x61e0c3888a876b 0x1d403c832f011d)) (q (w 0x6d449943bb8012 0x9f60db827c878b 0xffc207836d0f15 0xf362e688ce86db) (w 0x332a1ebc5390f51 0x35140a741818302 0x123444643dd8222 0x43401581dc87bf))))) (q (q (q (q (w 0x246c56682f08057 0x107c005410d861a 0x12f45fc42f18832 0xa76234829c87db) (w 0xfc4044807503b9 0x2a044c2b7039e 0x27f404480a300f6 0x196a044c2b7039e)) (q (w 0x2bb20e7c13d04fe 0x353a05fc2c5017e 0x15dc245426184c2 0xfe634f87a684ff) (w 0x8b411a8067043d 0x8c44d281e9070e 0x85424388e0843f 0x245a243fb8402))) (q (q (w 0x1066446813a880b 0x6e457e441b8bb2 0x10960dc84f6883f 0x2802218c1b9154d) (w 0xab221dc78b0db2 0x240dc842100f6 0x7740268460855b 0xca408d81b916d6)) (q (w 0x58436c404d899e 0xe3c22c444980ae 0x118c27380eb02ea 0x2bac07581e282eb) (w 0x932075c1d108c6 0xd9c07d438f8cda 0x1166004896081f7 0x241a7822b0631)))) (q (q (q (w 0x1d403687f48633 0x6e4046819916d6 0xa40c141998462 0x116c0bd817916d6) (w 0x6643a1804900f6 0x10c2014c2310372 0x60e42f81798722 0x159425184a90569)) (q (w 0x31e40328be70316 0x23c4645889711d2 0x238447885ff0bc6 0x10c65f684888723) (w 0x19f42ec8ad50831 0xbf433182770002 0x28f438586ff05de 0x10940ee40018bc6))) (q (q (w 0x1b41de4419883e 0x664230894b16d6 0xde45aa8385011a 0x1e2c1c58419092a) (w 0x12221c2c0090372 0x1c045f689231982 0x23a4000442589be 0x1ce43c54001912e)) (q (w 0xe442848001035a 0x232c47885ef0c36 0xdc2000c0090f62 0x6e451e87050e76) (w 0xdc647884cf0652 0x13420f819906f1 0x6b43c584cf0652 0x13647885ff06e2)))))) (q (q (q (q (q (w 0x10341b8c4311479 0x238402688ad074e 0xf2c051439191e2 0x1d0c03d847f0052) (w 0x85c1188199056e 0x1e2c26783290236 0x1341c8819d035a 0x23d43d888cb1472)) (q (w 0x198c19b40298002 0x18dc46b870b0f86 0x1ec41c285d300c2 0x2acc1b8404d91e2) (w 0x1344568217881a 0xe1a026c7b111e2 0x1340d6878b0652 0x1ec400088f50052))) (q (q (w 0x28e40c188cb1472 0xacc1ef891e8003 0x22345f68b568053 0x19f448689211752) (w 0x13617782fd0d02 0x116c036818d0779 0x252c0dc8b55172e 0x2a7a19bc0090f16)) (q (w 0xdc63c586d9081e 0x2cac24780870831 0x6e45aa81990016 0x12541568418870b) (w 0x141c21f8418855b 0x116c227856d03ea 0x1e407988d7069a 0x252c48f8029008e)))) (q (q (q (w 0xab45aa8385060a 0x6e411c889706e2 0x123c20c40298012 0x2e3c1a683918016) (w 0xab41c2894b00f2 0x8e401481ad0f16 0x2132014c0090372 0x3cc00c822319ce)) (q (w 0x664024845b172e 0x249a024c1b916aa 0x2ea443281cf0536 0xc1402483c10892) (w 0x167c44b804d06e2 0x18b4394866d0d02 0xbf433e8029115a 0x178c17788e11916))) (q (q (w 0x12659888f511d2 0x972026c1b90769 0x10842b7859d044e 0x1e45c7833702c2) (w 0x134192894b008e 0x11fc02481ad0f16 0x19f40dc82390052 0xbbc4708c8b05fa)) (q (w 0x28e459888f50bc6 0x23a43d888cb0002 0x355404140298012 0x2fb444640478012) (w 0xe12024c8fb09b6 0xdd4051404d855a 0x117403a806d01e6 0x20e0048b5513be))))) (q (q (q (q (w 0xd9449182770381 0x4f4432865b0cb2 0x11fc04183c10892 0x6e411c859f115a) (w 0xdc42f182fd05de 0x232c51c8b3111ea 0xe42041c0010f62 0xe2c0418199855a)) (q (w 0x28e43d8837107fa 0x20e01488cb0002 0xb3c28383bf0d39 0x2f41a582010b62) (w 0x28c0198031031a 0x1b40b980f30136 0x277c0ad845d00ea 0x6e411c8b550016))) (q (q (w 0xe2c0cc88ad0926 0xd12018c00907fa 0x27c03689df031e 0xc4210816100f6) (w 0xff41c5819908fe 0x8e404181ad0f16 0x232c51c81b90566 0x2400080290f62)) (q (w 0x1a045d480488053 0xbf433e40318cfa 0x126538803385de 0x178c1598c8b0eaa) (w 0x2714446803280eb 0x1c2c37f866304ee 0x20e2f1840f09be 0x1e2c1fe838b0331)))) (q (q (q (w 0x23a403a88e10106 0x1d659888f5112e 0xa8403c8b8f0e85 0x1e2c156804d1296) (w 0x2dc4568075035a 0xa405980c9018a 0x411c88cb0f62 0x60c0048a390372)) (q (w 0x29fa000c5b31472 0xc6c04c808d06f2 0xd840ff40298012 0x10dc21e85ed0856) (w 0x82a026c9771246 0x24e41678be7006e 0x19d444683ff01b6 0x5a401988d303c6))) (q (q (w 0x225c47482b304ee 0x15741f485e308c6 0x1d7431f86a50ea2 0x1ec42e988d71982) (w 0x1d647880010922 0x57c5d1811d11c1 0x12e425983fb1522 0x118c47880eb093e)) (q (w 0x5d2041c93f0922 0x234c22082f70792 0x217c03a80b3097a 0xfa466087510106) (w 0x74447885d311ae 0x28e4000849108c6 0x23d425d826880eb 0x28e4000846300ea)))))))) (q (q (q (q (q (q (w 0xcc1b3838e80eb 0x26fc4bb8277087a 0x178c064865b0cb2 0xd9c1e180fa8107) (w 0x10f41b3817e8133 0x1a5c13b89c70d02 0x19ba04fc0c90d1e 0x4dc12681b30cd2)) (q (w 0x2f615980c9003a 0x1b6c0d9827711dd 0xd9c02f843d027a 0x27c05e80f5033e) (w 0x1a4a05ec0c90226 0x3d40cf83671766 0x1044030813901e6 0x27c26a84bd017a))) (q (q (w 0xbf428880830226 0x42f180c905de 0x22b43d888e9112e 0x17b42e2804080c3) (w 0x19644bb8923086e 0x1132020c5e30cb6 0x1840c1407980f2 0x28e40b388f111ea)) (q (w 0x25a2030c87700ea 0xda403040758c22 0x242a030c00110ee 0x2412240bd8012) (w 0x3ae004894a81b7 0x2e6a07dc0091495 0x2439c411d8012 0x4f600482dc826f)))) (q (q (q (w 0xe620b0c0091ab1 0x246b941678012 0x5d600481a482e7 0x120a0c1c009065d) (w 0x24108418d8012 0x66600484e4831f 0x23a0d2c0090389 0x24028408f8012)) (q (w 0x3e004800e80a3 0x42022c0090089 0x2403e40118012 0x44c0b480488013) (w 0x198c31f82771696 0x10f437286db0d4a 0x178c06482b306ca 0x113c1d980ea8093))) (q (q (w 0x225c474804911ae 0x23d2024c305115a 0xac41a580491662 0x430c8a3903a2) (w 0x1ec443b80610472 0x217c5a688768003 0x263c000c2f50002 0x1864c98aa28093)) (q (w 0x5f41e586eb0e85 0x9b203ec09b0146 0x4440ab846102fa 0x8ac075834882af) (w 0x72430d8a5502d3 0x5f643b80011472 0xf3c61b41b385ea 0x8ca0e0c8e90166))))) (q (q (q (q (w 0x34e0a7814b01a6 0x42c08a82330711 0x4c43b410b81a6 0x4e0d98a390002) (w 0x26c61b81891361 0x8bc1f8834d00fa 0x8cc084878b0776 0x133c182818302ae)) (q (w 0x40da82a90222 0x4c0d988f11472 0x113c1d940139196 0x2bfc2b3813d11ae) (w 0x225417785ed05fa 0x271c49f875b132a 0x178c11c88970db6 0x231c4af8b7a80fb))) (q (q (w 0x103c50f89028137 0x1c40ab878b093e 0x1f40e084d90466 0x178c04d8467115a) (w 0x224447080011472 0x451c82390392 0x28e40e4810a80fb 0x183c3c741098002)) (q (w 0x8e4084807d11ea 0xbd443b8a390002 0x21da009c8cb0026 0x124009407d8212) (w 0x23c11583968027 0x8cc26c80dd0213 0x72426783290236 0x5f443b80011472)))) (q (q (q (w 0xd401781e68217 0x1152017c53d03f6 0x45401788d707d2 0x22b4085813f0286) (w 0x21dc03e81c908ce 0x23c40098a390002 0x134c00f402f85ea 0x8ca00fc145186e)) (q (w 0x7c0e4814913a6 0x124c03e88770472 0x4440008a390026 0x601782f50002) (w 0x248c17782431355 0x124000401392ee 0x29540dc81688003 0x213c64582b4803f))) (q (q (w 0x128c17f87c502f2 0x2f9c0c5809b0aca 0x14e420685e300ca 0x219c43d88a71156) (w 0xbfc3e6402f914a 0x2de41258012806b 0x1c7449f873b019e 0x1bfc38284a90946)) (q (w 0x28f40398a5d0e02 0x4e29c8577081a 0x2441908c8b0f79 0x26c25182ef068a) (w 0x178c0c58be70462 0x2a840d181ad0eda 0xd429c8013033a 0x61c3c38007081a)))))) (q (q (q (q (q (w 0xd60008007081a 0x11940178309088a 0x215a024c001000e 0x1ce206842502f2) (w 0x87c17782fd013d 0x5e442b80830226 0x131c03981ad0f0a 0x236c28885e3119e)) (q (w 0x1ce064800710de 0x3241268113013d 0xe1c03c80ea80fb 0x212451b87750462) (w 0xd743bb40798ab6 0x1e40bc80bf10da 0x19bc177807d0ab6 0x1042a785651752))) (q (q (w 0x178c0c5806517ce 0x4c04c81ad074e 0x103406480730a72 0xe04103832680f3) (w 0x1e6411e8b9f07a2 0x128c5d5856502f2 0x62c0328be70136 0x1ea41eb85770bc6)) (q (w 0x61c03c87ab0f36 0x1c232802f081a 0xd9417e804c80cb 0x13626f89810e02) (w 0x1a5c04f86610225 0x177c10f82ef05fa 0x1e240bc813710ba 0x23944498007035a)))) (q (q (q (w 0xbf401840798bc6 0xc62f18c8b05de 0x101c018817910b9 0x178c04d8079009a) (w 0x21d444988e50576 0x12403287af11be 0x42328007005e 0x5e4429403185ea)) (q (w 0x322c33680328093 0x13617785e300fa 0x2645f385650092 0x220c29c80c90082) (w 0x1f2417a886b074e 0x2892024c8c505fe 0x1c8421e84370726 0x331c3b1876512ee))) (q (q (w 0x10443c08387060a 0x21ac17f87c90092 0x3242bb853905ea 0x1e9445088c31192) (w 0x11a423280070062 0x5e443040318002 0x1f5c17a8879042e 0x33a4116404985fe)) (q (w 0x3ac34781f51236 0x8c41c3821f060a 0x6b43c682a502f2 0xbfc3eb8049033a) (w 0xe9c43c88d9098e 0x233447988af05ea 0x1c01887b311c6 0xc6000846908ca))))) (q (q (w 0x3ea032cadb0879 0xbd443389ed039a 0x2a7c3be82ff0f8a 0x308203cc40d0bde) (w 0x1f1403ec86713da 0x17bc03c81a3035e 0x7c454940799156 0x5fc12c85c90cde)) (q (w 0x18fc4bb873b086e 0x1c04382805b073a 0xd4c1b283670e16 0x10344c08a3d153e) (w 0x41c07900b7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644759605),(1,12953264180),(3,2040039),(4,9408699751442496397364),(5,14631420108),(6,16711688345),(7,1148513573028438068),(8,1153061707440464017),(9,39879416019372722246660264493194674196),(10,1031421083302281352),(11,100609676443681),(13,10323015089890020301927822603423069901654352658448),(14,93097618525725993520513029),(15,17181450397),(16,1315079681447600149),(17,15385052987366054592564),(18,127554490237064),(19,31435797993682744155455493),(20,72543408359145196150243473),(21,5792966772361092284561),(23,4868347822282056972457849523798069),(24,9372026972666462404661),(25,217710416273454),(26,39881200977895497420421316956740034580),(28,1116978479695929377),(29,38386973832974677137874972),(30,115759333165021759170863128),(31,8486470664937018941593),(32,5699671569552089666517103054069780),(33,594278926303732231059180494983),(34,8560127016499953066036),(35,66498447134107582007058576),(36,5152264391629749720118182468124697),(38,3122277208851043356507451356461266763650375684),(39,136903627317395),(40,70126220897294128854261932),(41,8892393599154546573452),(42,3726679198784576192529),(45,34155733455298681370779668),(48,14094136713517801914419),(49,9445881510103208362199),(50,3837305617284941905928),(51,9731907719),(52,38387896201690914952224790),(53,12282151047),(54,9731907717),(55,10268778629),(56,10268844169),(57,2776735446141290151303693260935474914387206169),(58,140202833854657),(59,936843840987472005),(60,5172631015614111110743799074332692),(62,77078208433830758365954112),(65,42374193279910798809567559171264684052),(68,614090803336742208756073513105),(69,140203236122769),(71,67102393526067036201074820),(72,34156176199688194714189870),(73,42374172997506639345862977524197367940),(74,86321931657268),(76,3837305617282056224773),(78,68007870329103000978653317),(83,572010484829167671),(84,41376602901658493032145805962541572158),(85,1044962114592628775),(86,1026944425064693846),(88,842259452048605331),(90,14021110830164813267021),(94,140200686117036),(95,968379485283254336),(97,3210116290738384977937),(102,16712081641),(104,454916894383251488),(105,7969714102104837242933),(106,84122639949876),(108,86321663205428),(109,12483674284),(111,8191210138977971642510),(113,84122639835188),(114,959350843269857414),(115,17114652855),(116,86321663090740),(117,12953575596),(118,117108995498036),(119,968379483135443008),(120,34156213156237182209867793),(123,1035927981531652233),(127,131951194325124),(128,1148544363515281623),(129,14429905031),(130,56826646987983072070371289755791048708),(131,7969714099905679753269),(132,549703715123988658184831287428),(134,68625776815223275156389486424987459637),(135,118761685901447),(137,1261038133911388167),(138,1117010915356762244),(142,1148550411634352305),(146,34156213151735781605679149),(147,100066027552821),(149,129661980063560699528552469),(150,10268745780),(151,7181353014),(154,1491011),(155,17181450385),(160,9187505487084369928276),(163,14362550358),(169,14905446628856175190060),(174,7969682573057946550336),(175,8043753310768690602117),(176,12819292332),(177,46525130010744942251767831228198420505),(178,3579060210200169848857),(179,140199410892957),(181,136354543165644),(182,140203907358895),(185,67102135280663800793243798),(186,1153027619761135761),(187,616563661100781970225081491660),(188,118210453495965),(192,67405584405334354543452296),(193,17114325164),(194,9408771827179080302737),(198,140202229817476),(199,8191223660772439761038),(200,140203907358815),(202,15033171992),(204,136905372475549),(205,95118292983860),(207,51177306289149382257757807293560307716),(208,140202833617053),(210,16175079617),(211,9150274192675846144052),(233,96768164659336),(234,32038895664264827462058000),(236,1153045212618424473),(237,77077876446516366821392574),(238,9798992004),(239,633902075796053850299794063534),(240,2555846079645711785406963728457750),(242,9408879932265995960510),(245,13134550210374361587757),(247,1315079681447600132),(249,11007066164),(250,15369347237),(251,11074052148),(252,38387896246749454301323311),(253,15369281669),(254,15237560097920403300371),(257,72543408417680995384344689),(260,1013427027099984005),(262,1153027619291398207),(263,16175128751),(265,38387564236884622717763642),(266,15503646887),(268,105563585683484),(269,3210116308882340356121),(270,628938224572367735905099096089),(272,136351724019838),(274,29319587432472646057697300),(276,9445746394417134698689),(277,12953460909),(278,127555161342116),(280,12953460881),(281,84122438541365),(282,127555161325704),(283,1261037034399776773),(284,16174817457),(286,103065612104109096442642487),(288,119687567144357779625836561),(291,16174686353),(296,34156065550752798072037401),(297,864775251229179968),(298,130307698565256),(299,1876020),(301,11437445230550092996630),(304,788217905451991176),(305,8620910540316525224013882622099503),(306,99141067442040627991724057),(307,84122438541444),(309,267917366304869876094748912471306516555154772466384962),(311,13208337187766832455727),(313,136905372737689),(314,9445818463007429484711),(315,15237582629110666403887),(316,17614360242809067532637432951517421589),(317,126038929274871011783213109),(318,1085487367500996744),(319,314473646385435442613838282814),(320,631421964071236519981839810710),(321,1026875694917255192),(325,21103786612797840941451959652892287038),(327,1153054008711561376),(328,12953460911),(329,1121528813937500375),(330,70126220897272134661693519),(331,1153054008711504032),(332,136904230830164),(334,136905372737751),(335,8892344039765556920453),(336,986405427121201300),(337,118208037281844),(339,136896043286552),(341,140203236270263),(347,131951194415241),(348,262462330902642123870004674578),(350,9408839372927153684625),(353,136905372664001),(355,1059714758702704968114723266585),(356,572019281996005463),(357,767606847874518221259964350482),(358,15238051037011849756759),(361,19647332212727234408218646),(362,8377170021391626157596037717229671),(363,534855084039571235893722669109),(367,7969714099905276977204),(369,1396146124343336982),(371,32040297616816628411195398),(372,15827698275141298602004),(373,1819512527936405533),(376,123709689569425),(385,954848892909838389),(387,8264825944947502260245),(388,954848893110493205),(389,4685909891720541372436),(395,38387896287281850947977286),(396,1153027620298219680),(398,548888),(399,86321730314292),(405,140754603065551),(406,4169419070954329546769),(408,15101288605),(409,1117018060437200981),(410,1085494516071661704),(412,140752589430960),(414,1744948),(415,4685909891720541683777),(424,126045163959114853190877234),(426,14648255077280829849604),(427,1261043631469543441),(428,1153061708514205879),(429,9445881516150925041857),(436,140202833797313),(437,8301741982433502363700),(438,74962293128621577533661265),(439,14227914836),(441,7748194937404992988558750296588350),(444,1080985420899664029),(449,1080990367291875392),(452,7969862720892540354693),(453,127008022601863),(454,4868332955213120127281992664490120),(458,16624574865259053319356424),(459,869299193499590809),(461,9445818456959444689053),(463,1022608598670229526448183894038),(464,564565947841357300281914335296),(467,62129320009813),(468,936843840786145416),(469,15053020595190753755202),(471,968360241816305809),(472,123625246117896358929367065),(475,136904298946775),(476,4685909891718998056985),(477,77077212075463599038013581),(478,614076596539639133972722679824),(482,972895727549358216),(483,31435871731111196889497625),(486,136904633532516),(490,314470925970277376929588224038),(491,1035911484763086872),(492,520010946504559467480336860187491008421908),(493,3579091736498079531030),(494,7969961797884177514512),(496,2251609936497299083896645445173292),(497,1860056472676393039),(498,34155733455306929922613268),(499,463926292660912148),(500,136355549839465),(501,12618689956779578343446),(502,123709555400887),(503,508962288934559769),(505,7969961775891596714069),(506,131954281152565),(507,62129185677397),(508,68914380100251552657973272),(512,594280135598662363146342801432),(513,1607840598012960793),(514,140753663172765),(517,127008022519913),(521,136349240926345),(522,2271892347914856037619194541916176),(525,983009018435182895615164170244),(531,9187455935386055524416),(540,1148541614803255489),(541,614061784652414411177441099801),(547,1540300897656692758),(548,74962293070094573854990345),(549,136899398893592),(550,1062975417953394828),(552,1148550411634614487),(553,1914087020935282696),(555,2039860),(556,1085491218207924381),(569,1603340847884836949),(573,136899399024664),(578,14351864157159685283844),(585,16175145191),(587,1148550411634352311),(590,4501491996077509025817),(600,9445746394417134674113),(603,10268778631),(607,11611185204),(610,12581422609389813776469),(613,106115154362503),(619,9408839379524223475862),(630,4685981961960238669925),(633,28723593324),(641,13208440776058035019846),(645,2576128493481083588463310051647513),(648,69826572492885),(670,15638257893),(684,4685896380920317272089),(700,279808000370424893023302664236),(706,945896811412547764048678862926),(716,1080995317645164718),(724,9372026980913873535142),(741,1927607717301207090),(754,4021678473082940276764),(756,4685968444562810036279),(767,136354877808745),(769,1153061706366836926),(788,972861642218995745),(789,3837359660480470450184),(791,1823994134176776196),(792,3318039),(793,123622995615119366364069913),(795,1585329197751148561),(799,3547445),(804,3481873),(807,14942245541958624911366),(808,3186967),(814,3449113),(816,3514649),(817,3547417),(818,3219739),(828,117110270566547),(830,1783483730447679532),(832,1819512527466643500),(833,1842030525603495980),(834,15237560095721782919194),(847,572019281996062817),(850,3547447),(855,285879952189649323800356369704677015495351146732011564),(861,3547457),(866,4685909891720541290516),(867,3481929),(872,1878068121400131634),(876,136349105725449),(879,549498533872025620),(881,680100175360483413),(891,77380144799411771899355281),(892,140204444410049),(893,1153045212618539165),(899,3514721),(905,15385071003414905397316),(907,3481957),(910,3383655),(915,13245334262553636167702),(919,7674638256168252850309),(925,3481969),(926,14021065786471286882326),(927,31435023095294520595759112),(929,136354073264332),(930,1116993323170717828),(933,999917329071923353),(963,85772107948056),(968,3579051200253008257049),(969,4169428079254438543428),(982,1878058225996832804),(987,122060489269405),(993,508962289739923488),(1000,38387195238940657437827097),(1006,3800421139084684238868),(1011,32039670540121858879045636),(1015,1612349146651205719),(1017,8376892688969767052951997208797193),(1018,62569032400989367489888392),(1019,1540282755445891091),(1035,1531279404347662361),(1042,1531279404348096532),(1049,31435023104301719850500104),(1061,120411020517526),(1062,3136252754899148914708),(1074,3136252754899148898312),(1081,120956816400531),(1091,72846082666534654589804701),(1092,1121512867729973332),(1094,14647012062339038109700),(1108,29319919505398866802827289),(1116,881501563393400308432514744324),(1139,186923755462741),(1141,1531279404348096589),(1148,2892057),(1151,193520556580881),(1153,210015244501054),(1154,1540282755446382614),(1156,17114603713),(1159,3416421),(1163,3383639),(1165,3383607),(1169,3416445),(1172,4501460470880117825568),(1173,139654687866980),(1178,1720444884026400827),(1181,186922815889428),(1183,3383679),(1186,4685981960860726853680),(1187,4501514521223411597392),(1194,136350247157824),(1195,1860053722890649650),(1198,3579091735399373602836),(1206,136349710737540),(1208,140204377366732),(1210,17114259606),(1211,3416405),(1213,128105990357056),(1215,228704928792608),(1216,3579051200253008281620),(1220,9408663684156731105303),(1221,210015244632158),(1223,15101255833),(1226,210015244632126),(1237,262470492037476332793191841836),(1247,3416373),(1248,2924885),(1250,1261061223655587857),(1260,210015244501039),(1264,13134550210374361849892),(1270,9482747966750613733440),(1271,116558702215221),(1275,3137879),(1276,9150557926050648621188),(1277,3449161),(1279,3837359660480604667912),(1281,3137847),(1282,1585336894333050960),(1288,11806488200064608370720),(1291,4686022487209387999264),(1293,1026926273861558336),(1294,5940522681410972680260),(1296,26297272838396777641328665),(1299,3514711),(1303,208915397484645),(1308,16644276277),(1309,4685909891720541683732),(1312,136903559659604),(1316,1531271707766267929),(1319,28412966863738020437475350),(1320,28412966809694825110355993),(1322,140750441808029),(1323,186923755413586),(1326,34156213156237183216386080),(1327,186923755413524),(1333,139650862661685),(1336,1787965337157812228),(1340,8486204891529061244949),(1344,186926976639044),(1347,77380403053827703516528797),(1350,140202431127709),(1355,8707655931444088512657),(1357,12752216221),(1360,864776896871931929),(1363,106115154444448),(1364,1585320401456832537),(1369,508962289740324896),(1373,136903559774294),(1375,463918596079403028),(1381,1603343596663906372),(1383,15237402456538739040278),(1384,136903425556564),(1388,106115624206493),(1391,3579091736499086163988),(1394,139648446742581),(1400,102767107247278954608328724),(1401,38387564200843730533793814),(1402,1153045212618424477),(1403,463926292795531286),(1405,2576128491667288936085707345477676),(1410,140204444229789),(1413,1116971878934913049),(1416,463926293265309781),(1422,572010485298741280),(1430,7674638256168252801159),(1431,13208364209916567396390),(1432,140203907539137),(1435,572010485097414688),(1437,136904230862944),(1439,6494006103054195196039),(1441,12752183431),(1445,1396149973036507155),(1446,14429986999),(1447,136353871831094),(1448,1585336894333083680),(1451,193520556679200),(1453,62870636594536924620849285),(1454,14094708658021262041135),(1457,3456759802610970293228846808983953707041439748),(1458,3137817),(1460,140203907670241),(1461,136353871487108),(1462,1720444884831576111),(1463,32039153918684608174850087),(1464,1153061705292841117),(1465,2150158273491163044391430960373764),(1466,1148550409084076189),(1467,1004420927289540672),(1470,122416283404802379166720006),(1474,12101532540045589946385),(1482,186923084324932),(1486,229255758520405),(1487,2576128490155799620174094440783916),(1495,17114521783),(1496,1585336895406874711),(1497,122060220317767),(1505,32040297616812779986280454),(1507,4686022494356415168544),(1514,125351909523523),(1515,229254953082957),(1518,1477237858758156356),(1520,193521630584926),(1521,1585320401456799761),(1522,9445881505701805949078),(1523,4685981960860727042128),(1527,1121515609998917656),(1529,3579091736498884837398),(1530,8302007697010741919892),(1535,1035946675980648582),(1540,314468810017979606455774879790),(1546,9445881502955711504567),(1555,12101573076290526978065),(1556,572019281996030039),(1559,436899197472735254),(1561,140202162692249),(1563,1116979029519540358),(1568,572016532814282784),(1571,572017632325910560),(1572,14093884482798926438455),(1573,1121528813937500376),(1577,1153061708313141438),(1589,13577312605488242237457),(1591,6287858970060813434039046880198678),(1600,421971072473048146018337963683278921867286),(1601,14093884491596093464663),(1605,4686022490505305563183),(1615,1153058409375604949),(1625,954848886466486293),(1629,11437373172956055117849),(1632,208915733028965),(1634,229254953082962),(1635,1720444884228038718),(1637,7969961814378463568008),(1643,990879889489084549),(1654,1531279404482338836),(1655,945897415875457571913424764975),(1659,14093884496544365289527),(1683,106113677393948),(1693,13134550211474074664996),(1707,1148541614937350327),(1716,15089819494548301324294),(1728,32038895686787773938122796),(1733,16644276289),(1738,136351724003460),(1747,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x7d40778183011d 0x156c4a3408f83f6 0x170421585070af2 0x10f421b835f06c2) (w 0x3d46378b4a8137 0x198c31f8113033e 0x23c04d86e50d4a 0xbbc17e88490566)) (q (w 0x2ebc04c897b10da 0x2ddc5508383074e 0x1be4431887110de 0x1c02d819d035e) (w 0x119401880790bde 0xfd202dc40d0002 0x402d80798df2 0xafc3e1405b8062))) (q (q (w 0x1f2047c0c915a2 0x324455808f035e 0x4232805b1966 0x11ea018c0310bde) (w 0x400387a9074e 0x110c0188bef0f5e 0x270456540318002 0x2cec02dc365087a)) (q (w 0x228446188c9060e 0x11a423280070062 0x1a7c3e540318002 0xbc457407d8fae) (w 0xbe19d80070b9e 0x237c47180730069 0x32419d80071116 0x12201ac001005e)))) (q (q (q (w 0x132009c0c90026 0x2f9c02088550aca 0x1f446c88d102f2 0x14e4064809907e6) (w 0x4c0d1840d17aa 0x1f4a009c40d17aa 0x142c42e82ff02f2 0x23cc47288d509e2)) (q (w 0x173401780350026 0x1eca009c0010062 0x4c3d487af07f2 0x4e00080070b9a) (w 0xbe00382f510dd 0x9fa01ac5cd0001 0x4bc4768871061a 0x2020c54f0aaa))) (q (q (w 0x1a7c43640498b9e 0x17341fa8a6b05ea 0x4e0098001005e 0x2cbc281893516dd) (w 0xa2438e893f021a 0x49426f8a5d0dfe 0x1be4000402f8aee 0x14ec467404d8026)) (q (w 0xe8443340738a72 0x6bc047808280fb 0xd402685cf00fa 0x1e400980310002) (w 0x112a009c0010026 0x400980350802 0x1c9c28140138062 0xb5c054837701e6))))) (q (q (q (q (w 0x297a01ac577061a 0x13b2026c8a1060e 0x21e443780798aee 0x2cea041c07310da) (w 0x23e46688a10a22 0x238c46785111149 0x8a425881768137 0xedc0038443015a)) (q (w 0x1cc2bb84ed0c2e 0x32402d4073800e 0x2a645788d9013f 0x2b60e883190df5) (w 0x173404d80730151 0xbd40414073800e 0x23c03985cd0107 0x1e423d4073800e))) (q (q (w 0x1cc3d487b307ae 0x40098031000e 0xbbc5b140738092 0x178c15981fd04c6) (w 0xfb442e40798e3a 0x27840f581ed00f2 0x1b6c37086a50e2e 0x13c41b2843d0dca)) (q (w 0x3242e688d50a6e 0x224c47288f31156 0x1cc3d788df1192 0x40098031000e) (w 0xc1c02d40738092 0x1e646188a11182 0x23e433809f10d9 0x1e404fc60900c5)))) (q (q (q (w 0x232203cc0070b9a 0x1240398079013e 0x4c0188001000e 0xfc0c0874a8027) (w 0x1f3453c83e48063 0x22944678365078a 0x11b40948007054e 0x28740a6403f8b9a)) (q (w 0x219c50d8111029e 0xbcc07883dc8093 0x18a2039c577061a 0x1cc42a802f0222) (w 0x110c01f80410092 0x8cc2e6800d08da 0x233a017c40d009e 0x25dc38e893f07b2))) (q (q (w 0x260438086ff06ca 0x5340ce80b309be 0xbc08b88891996 0x8cc2e6846d000e) (w 0x22ba017c40d009e 0x11b401788d907e6 0x173c29983f50b9a 0x34236861f0bc2)) (q (w 0x214a017c0010026 0x8cc2368031006a 0x232400388c3009e 0x21ac46685cd1182) (w 0xdec18b4031801a 0x295c3f385c117ba 0x1b0436d82070abe 0x4341ea80270516)))))) (q (q (q (q (q (w 0x13c429c82b3061a 0x1b6c540402786ca 0x214c08b82d5029a 0xc44508365004e) (w 0x21ac46088cd0a72 0xbc46288c31192 0xc74006846d000e 0x13c11985cd0252)) (q (w 0x1f2013c0010026 0x11b400685cd05ea 0xbe0068c3307ea 0x232446083a70531) (w 0x1c013802f1186 0x9e00980010b9a 0x34003808307e9 0x1c013809f0b9a))) (q (q (w 0x4e009800108da 0x21bc17f81990f99 0x6643e54027800e 0x1f12017c86d05fe) (w 0x1e1c17f87cf0a16 0x8e430a8a5515ca 0x21e428588668063 0x173c018879b10e2)) (q (w 0x9c2e6802f09e2 0x215a013c0010026 0xbe003886f169a 0x18545a68a55024d) (w 0x2a5c3df40318472 0x11cc17f82470ab6 0x2e1438b8777017e 0xf9c36186e103d2)))) (q (q (q (w 0x32450d827b14be 0x212429b85cf10ce 0xbc018879b10da 0x400985cd004e) (w 0x8b413a81de804f 0x34ec23981e90ab6 0x14dc1b286e10e2e 0x230446188a1009a)) (q (w 0xb0c30a85cf08d2 0xbe06680070472 0xbc2138c4b10d5 0x33422185cd004e) (w 0x8d2013c0010026 0x192017c22d01ee 0x16f411a83ff00ae 0x11cc3bb855b048e))) (q (q (w 0x7a43638717170a 0x14dc52f83e70dc2 0x3242e6886d1436 0x1be43cd886f10ce) (w 0x181c06685cf000e 0x14dc262802e8063 0x5b460a804d09e2 0x11a446088c31142)) (q (w 0x1c11c82c30b9a 0xbe30380cd0b9e 0xbc213806310d5 0x110c01386070062) (w 0xbd40098001000e 0x2ffc181814c8027 0x8cc2e78111078a 0x4c003804f08da))))) (q (q (q (q (w 0x165c02840018002 0x8542d485290476 0x56466b40138a7a 0x8ac0b980db1b2a) (w 0x2652013c321068a 0x217a017ccbb1406 0x3f41cf40318026 0x22f429e801310be)) (q (w 0x15fc017403591ea 0xbbc2568afb173e 0x27dc4c5402f85fa 0x8dc2be803306aa) (w 0x1a432c8b9f0626 0x217c07e802f006a 0x22f447488970026 0x21dc47a85e311e2))) (q (q (w 0x235c17e800111c2 0x1cec35740138f62 0x1d443ac893f07c6 0x4c29d855d145e) (w 0x23c445e88e9112e 0xbbc00088f50bc6 0x309c0ea401385fa 0xfa41b1894519de)) (q (w 0x27ec39d85d311ae 0x1d443ab8759127e 0x4c2b184090bda 0x23d42f188f111d2) (w 0x4e17e82ef0f62 0x84c1f1823d0061 0x24ec36f88d70db6 0x22b406484290a22)))) (q (q (q (w 0x1ec444b82ef0026 0x178c4788001117a 0x4e470887711ea 0x1aac33282ff02a9) (w 0x276417280fd062a 0x1a1422387f71206 0x178c3a88917127e 0x445e842f0956)) (q (w 0x1ba41a88032806b 0x3f403484470626 0x10bc25585e30566 0xd466088d70062) (w 0x21dc47887b111d2 0x22f400988f511c2 0x10245f340138002 0x178c645802f0122))) (q (q (w 0xbe17784ad0956 0xb2424f825f004d 0x9e61488cb0922 0x3604048840904fd) (w 0x22f2018c5e31356 0x331a013c001004e 0x1b6c38e893f04de 0x9c45680c91276)) (q (w 0x1f54017885f0062 0x255417f82ef05fa 0x30a41be84ab095a 0x23a444b82c90bfe) (w 0x21dc3d88001117a 0x23c447a80130a12 0xacc640401385ea 0x74082402781fa))))))) (q (q (q (q (q (q (w 0x1a8c4df8661144e 0x2424465401d8d3a 0x5ec1e98742805f 0xca422086050b26) (w 0x80a018c1b9151a 0x181426b85930086 0x22c02b838d01b6 0xb0409c81e90462)) (q (w 0x6e419480fd0566 0x5c415b87f48067 0x2340cb818f015e 0x2cc0188379030a) (w 0x19844e2878b0066 0x6e434e86a3137e 0x232c23e80270652 0x21dc2f788f111d2))) (q (q (w 0x1ec442f80fd0026 0x1f5417e8001117a 0x127c03a849f05fe 0x9a018c8770026) (w 0xce17e870b0d4a 0x232c03a84c30025 0x23a4018803317c2 0x21dc00985ef11e2)) (q (w 0x22f43d8885f11c2 0x78445640318002 0x23a442f80fd0062 0x400985ef117a) (w 0xaac47040318f62 0xc643b80310026 0x1a8c4918a270e79 0xbf401380910d3a)))) (q (q (q (w 0x225c25084a505de 0xf1c10280fd11d2 0x14e400088bd06fa 0x1664148834a804f) (w 0xca421c8c530c06 0x1844018850912aa 0x124443b80131196 0x9c46582ff0faa)) (q (w 0x23c43d880130bde 0xb1a013c85f0062 0x23a401383eb144e 0x22f407e80130bde) (w 0xc43d8885f0002 0x22b40648abe804f 0x1ec442f80fd004e 0x9e0188001117a))) (q (q (w 0x2340c781db0e5d 0xc8c049815f075a 0x27fa019ca8d0372 0xcc3c586d9035a) (w 0x103429c837d0a12 0x22f4465849f11e2 0x1bfc5f040358002 0x23c446583eb122e)) (q (w 0x1e2c0d6843a807f 0x3fc59f82da8083 0x25c4014815f00f6 0xfc01980f309a2) (w 0x14240098679151a 0x232c02081cd08fa 0x22f41be88f10a72 0x1f5401a87b10002))))) (q (q (q (q (w 0x1ec4000847d05fe 0x355c43b40298026 0x21dc00980310052 0xc401484c3004e) (w 0x9e43b8013004e 0xd8425084a516e5 0x1e4c4ae8099157e 0xbc2148539081a)) (q (w 0xc401388ad0192 0x445e88e9112e 0x21dc00988f10f62 0x2243c5401385ea) (w 0x9e4788285051a 0x1e2c18282af0689 0x1da40dc8be31206 0x245c51387d50dfe))) (q (q (w 0x4c25383eb05fe 0x22f447087b110ee 0x83456740298002 0x2a1a017c1390cb2) (w 0x2d8a018c3ad082e 0x1bc418886a505fa 0x221c24f83eb00d2 0xacc00988e9112e)) (q (w 0x31400085e31916 0x1d0a019c7b1016e 0xcc20e816b0f6e 0x8e41be86d9005e) (w 0xc400088bd0f62 0xc600986190922 0x2a1c0198449005d 0x28e424880310846)))) (q (q (q (w 0x23841be87b10472 0x186447a8001117a 0x11643ea40318026 0x2554018885f05fe) (w 0x21dc00980291196 0x5ac37b402991ea 0x1f52018c6d90892 0x4c11c82ff16ea)) (q (w 0x2f8a014c8770052 0x72019c9c511f2 0x2f0c1678a4f085e 0x1bfc05a811305fa) (w 0x124c1cf87510cb2 0x129c2f182b30a12 0x761dc83110626 0x262c10084930529))) (q (q (w 0xdfc3b48a510b0a 0x29c43998a27006e 0xbf433e868306aa 0xc4400e80c5016e) (w 0x178c25383b90626 0x2dc200ec5090b3e 0x7447a860f023a 0x225c42f82ff0faa)) (q (w 0x22f43d8801311d2 0x1b40ee401d8002 0xabc10a83350996 0x1f5433c80330f16) (w 0x4c47a84a705fe 0x7400088bd0f62 0x7424b88770052 0x7601488770026)))))) (q (q (q (q (q (w 0x196413b82ef05cd 0xbc1ca813906fe 0xbfc3ea84910062 0x430c88bd11d2) (w 0x178c3d8885f0566 0xbe28480130472 0x1ec406084050fa9 0x23d2018c0130c32)) (q (w 0x1864018835b005e 0x255430c82970026 0x4c014801d1196 0x8e4106401d90ee) (w 0x232c4aa8cbb0c32 0x217c17481650d46 0x1ec406488770026 0x23d2014c001117a))) (q (q (w 0x2afc36288e1092e 0x22f43d880c90026 0x1864147402f8002 0xc8401788cb12aa) (w 0x4c00e88ad0052 0x2b6451c401d90ee 0x217c19080130472 0x21dc3d8801d01fa)) (q (w 0xee2009c001117a 0xbd4009401d860a 0x15c13e86d88027 0xbe209827c8053) (w 0x186c17f801f0fa9 0x2812018c87709aa 0x1f5407082a106da 0x1da438388ad05fe)))) (q (q (q (w 0x6fc1a283051206 0x129c43b82390026 0x22f447a80a70062 0x1bfc5d840318002) (w 0x23c461488e1059a 0xce45e88f5094e 0xbfc3ea8321072d 0xc442f80330472)) (q (w 0xc600088770026 0xa441158a9b01b5 0x7240188329068a 0x4c43b82ff0faa) (w 0x35c072403185ea 0x75c4b6815d0296 0x21dc465820908e2 0xd0c0b7844c8067))) (q (q (w 0xd606f819301d6 0x42407583430029 0x9fc47040158096 0x95420885330a7a) (w 0xc14075855b077a 0x4fc00a80df006a 0x238200ac0dd186e 0x74c29e820115e6)) (q (w 0x8ac0234035846a 0x8c4148817b00fe 0x3cc4b681fb006a 0x21cc11980150292) (w 0x445e84e109c6 0x23d42f1801f03ae 0x232c43b80130342 0x1bc1c440158062))))) (q (q (q (q (w 0x21dc0eb80d312da 0xd601888cb0026 0x10a447880150665 0x445e8033115a) (w 0x21dc00981a111ea 0x28e401a80311196 0x186411c81d8802b 0xc44658013002a)) (q (w 0x1bc4b6401390ee 0xbd400940158296 0x1e9c006886c8027 0x1e8400688668063) (w 0xd62e780128067 0x1e8a01bc5cd011d 0x1734018403f828e 0x21d400687ae8083))) (q (q (w 0x11e2e681408087 0x1f342e6805b0f95 0x173c3e28309000e 0x1f4c10c8013001a) (w 0x41c069400d85fe 0x185c00f4049836a 0x13600088690097 0x2aea027c6170df5)) (q (w 0x1c45a889f074e 0x14601a80010026 0x2cea02bc0070799 0x21b202bc0571852) (w 0x15c2e6892b160a 0x15e028800d0026 0x1fbc4508b9d0e3d 0x17bc04d85771852)))) (q (q (q (w 0xfdc452405b89ea 0x219c4f6801e80c7 0x213a032c0fd15ee 0x27044124069808e) (w 0x1a421480c908e6 0x1574006800100ca 0x14402b806300b6 0x1460098007006a)) (q (w 0xfc01983f70081 0xd4009800100a2 0x4640ee405185ea 0x15e4ba811f12ea) (w 0x217455f898911e5 0xdf40b280c91476 0x4c00388df0086 0x232445580011176))) (q (q (w 0x10e17a8051006a 0x14605e822b15e9 0x4c30b801f0019 0x16e01a88670086) (w 0x10c006804d0025 0xc1410d8856809b 0x21bc30b804f015a 0x1f72031c007054e)) (q (w 0x12c42440658192 0x34021806300ca 0x1a602d804d0026 0x1a401b86170159) (w 0x16c0268063006a 0xd6009800d0086 0x34c02480dd04a5 0x6ec025879b08ea)))))))) (q (q (q (q (q (q (q (w 0xd4009800d0086 0x12c43a403585ea 0x185c028804e806f 0x12e3f983a48093) (w 0xd400682f5006d 0x2902006c0430026 0xce201ac0130002 0x4a423c82390c2a)) (q (w 0x4c00688690586 0xbd401a84330002 0x219c23c82c2806b 0x4c00681290b9e) (w 0x7469340378002 0x8e417f834f068e 0x27ba00ec00d006a 0x213c00e88af0092))) (q (q (w 0x4161846f008e 0x7600680130c26 0x184c00e8c9f10cd 0x4c00680cd006e) (w 0xb0c19c8478803b 0x4c00084330252 0x21ba01bc00d0472 0x2124009800700ca)) (q (w 0x10e00e8037006a 0x1b841be87f308a5 0x2bc427885370db6 0xb142e6886d1436) (w 0xdc431886f0086 0x3242148013000e 0x255a01bc035003a 0x2124289893f00c2)))) (q (q (q (w 0x129c10e86db01e6 0x10dc3628a3b02ca 0x21e4435886f0bc6 0xdc30386130c2a) (w 0x400e84290192 0xd40068013000e 0x173c019400785ea 0x7617a80070026)) (q (w 0x129438e86c704d5 0x2c4436d86e10942 0xc41be853714ae 0xc6214831d054e) (w 0xce00380410025 0x13d458884a70061 0x167c00982a70066 0x4003803f001a))) (q (q (w 0xce2000c2f5003a 0x9cc309879b0472 0x4c0068001032a 0x7a000c2f5000e) (w 0x412b40078c32 0x4e000833c801b 0x3b200ec00108ad 0x184400840318002)) (q (w 0xec0d48b1c8023 0x58a019c4a7061a 0x4ac279403596a2 0xee436283130bca) (w 0xde00085e301fa 0x172a01dc58f0655 0xbe4289830f0572 0x2c7462380b90256))))) (q (q (q (q (w 0x178c253830b067e 0x1060008429035e 0x19743838b570069 0xd60d786b50d72) (w 0x7ca021c0010335 0x406a40478002 0x13600080e28093 0xa8a027c00103dd)) (q (w 0x415c40518002 0x18600082de80b7 0xdaa031c001063d 0x445c40658002) (w 0x1ce00080d880d3 0x252011c0010045 0x407440758002 0xe000800280f3))) (q (q (w 0x69a03dc00103ed 0x400b407d8002 0x1fe00084be802f 0x3a041c0010259) (w 0x4022400f8002 0x860008020808b 0xa0a004c0010011 0x7447840018002)) (q (w 0x22e00e88ca8113 0xa7a03cc07903b9 0x2ecc1d2406d80da 0x174099408d86ce) (w 0xbe434082790c5e 0x81c48d865d1696 0xb4c35886b5040a 0x6ac176828d0682)))) (q (q (q (w 0xea4130816680bb 0x6ec15b82f10776 0x9c43238084811f 0x25c635888d06f6) (w 0x192439d808d04ca 0xd0435a86b713f6 0x1b643c581ab0822 0x12ec07980f9011e)) (q (w 0x167c0288331004e 0x59c04e82bc804f 0xbc404783a916d6 0x6ec02884bb056e) (w 0x9c02e40858662 0x17fc47080850f16 0x2df2013c59f11d2 0xe044bb81530fce))) (q (q (w 0x196c17c836106f6 0x4ec39f88330032 0xc1414080f316d6 0x1e2c0d58411004e) (w 0x23840dd80850db2 0x66474859f0bfe 0x772013c36910ed 0x56c13e405d8092)) (q (w 0x48404380670326 0x4c4564067836e 0x23e20581dc811b 0x8416586510cd5) (w 0x1eb42e4842d049e 0x25dc21a843d0e26 0x2f5c1b9402186ca 0x1a2048c97711ce)))))) (q (q (q (q (q (w 0x1a9401040938cde 0x172010c70b0e02 0x28c0a48087005a 0x91c0de80710142) (w 0x137c47f83ff0f16 0x1ec408888d70042 0x1d40154021801a 0x6c43ea878b00a2)) (q (w 0xc3408880210352 0x3312010c7b110be 0x285c26d87010b82 0x8601088f08057) (w 0x1ec40418051011d 0x3446b853711c2 0x6c41d7878a805b 0x172431882ca810f))) (q (q (w 0xd0421a828705d6 0x2ec35d86a512ee 0x23fc02a870b0e02 0x172047c1a906ca) (w 0x6f411a814900f6 0x1e2c12380710716 0xb43ea8111011e 0x84299853711c2)) (q (w 0x217c18688e911e2 0x144400687b111ae 0x3446588d7011a 0xb603a80868043) (w 0x1c4c31784f90125 0x2ec02c890f0f5a 0x15431587010196 0xd940d4840f11fe)))) (q (q (q (w 0x7741ff8b2c80b3 0x2cc024804d044a 0x91c03881bd0292 0xbe017878a8093) (w 0x26ac3198b6516d9 0x178c06882ed0756 0xc3401a83410492 0x4d401584a9035e)) (q (w 0xc340d78b3711d2 0x232c00688d710be 0x8643b808d0042 0xb640ee804302c1) (w 0xae081812300a2 0x22f401088771b16 0x6e407583448043 0x1fc30d8239006b))) (q (q (w 0x1e2018c031003e 0x204029404d80e6 0x43c42585af0016 0x10c0ee804516d6) (w 0x14423f823f00fe 0x17bc0188035003e 0x117200fc2390006 0xd14075807716d6)) (q (w 0x70c3808aa9093e 0x1e443c5897707fe 0x11fc1b28055102e 0x68c00988ad1b4e) (w 0x23c411c801f0faa 0x232c46b80030f62 0x1c1c31b401f801a 0x4dc517878b0eb6))))) (q (q (q (q (w 0x17bc00f859f0c36 0x178c00187b111ae 0x8445e800d1196 0x8649f8090803f) (w 0x235a00fc01d003d 0xf46244031801a 0xd60188877003e 0x7c01a87d110ed)) (q (w 0x21dc019836e806b 0xce01a801f0026 0x160c2b4805b0da1 0x2c745f980a50e02) (w 0xc2c26d8c471882 0x13c400988ad0852 0x235c47485e3094e 0x3443b885f002e))) (q (q (w 0x1ec0378024806b 0x85424982db0e8a 0x1ec442f803511c2 0x96019801f11e2) (w 0x10437f82cd11c1 0x6bc00988ad09b6 0x94474887710be 0x7400f84a70066)) (q (w 0xce00187b0804b 0xf6c170830107c1 0x30bc4948b1d178e 0xdc2f184a70346) (w 0x4d447488d7115a 0xd600682c501fa 0x1f546d381a315bd 0x6e411c8aa6806f)))) (q (q (q (w 0x23c442f88ad006e 0x129c0098033006a 0x94001833b003e 0x29c4564025803a) (w 0x217c00b8c40806b 0xd4018855d10ee 0x9400f84a70026 0x320c1534017803a)) (q (w 0x33043a8893f0f62 0x34001833b0002 0x31040ba8b0a8003 0x157424e885f0faa) (w 0x17bc30d80350062 0x42f1859f094e 0x7c01280170026 0x235a000c08b003a))) (q (q (w 0x200bc00d003a 0x1d45fa401f931e 0x1ebc14e87b0804b 0x7e000803f003e) (w 0x77201ac1a50001 0x284201bc06d00ce 0x1acc176868116ba 0x13c3d6869d0ec6)) (q (w 0x31c327866f05f2 0xb1409a86d910ca 0x3e4456836511d2 0x14425e8036807b) (w 0x196c0108658806f 0x1e2c0d5803d06ae 0x135400988ad006e 0x23a416281350002))))))) (q (q (q (q (q (q (w 0x5c00f8d8b061a 0x1a943b580908043 0x4d400084d50d3a 0xd443b403d858a) (w 0xd9443240218042 0x414e8020806b 0x22b46d380348043 0xac42f40358252)) (q (w 0xa745a788771b16 0x902010c0010042 0xbb450882f90836 0xfe0d586bb0cc6) (w 0xdcc020c5670bd9 0x1b943ae876b172a 0x21945a580c7007e 0x1b64186803d0356))) (q (q (w 0xac01b885f0f16 0x22b4003887706ca 0x7c00084d50026 0x225c47480170bc6) (w 0x69417d8876800f 0xa4c00080070faa 0x1e00080210a66 0x224003801d1179)) (q (w 0x1940318266800f 0x1ec4000808312da 0x1ec400188771b16 0xb4405589948007) (w 0x7e48d893f159e 0x2b3c16885171329 0x3022010c91b127e 0x7e401086db11d6)))) (q (q (q (w 0x178c18680fd002e 0xae00385590852 0xde287850d1441 0x1dac57d86a504b5) (w 0x10401b8cf70bd2 0x13c4010875105f2 0x5c2f1830d01fa 0x8600385590852)) (q (w 0x35a420a837f0745 0xde67683570262 0xb8a010c0210055 0xda015cb6d1406) (w 0x30240158a1106ca 0x1b0436d80410756 0x7c35887510cb2 0x12ac01088e10926))) (q (q (w 0x3f41868559095a 0x23a400b800109aa 0x4c45685e3112e 0x3652001c003000e) (w 0x13402382d900f6 0x1ac02640079686 0x1fc02180471b2a 0xc42f800702c2)) (q (w 0x69443b40039b16 0x600e80010006 0x21da001c01502a1 0x447840078066) (w 0x4c4568333003a 0x452000c01d001a 0x137c0a483ff16b6 0x560168075038e))))) (q (q (q (q (w 0x543ea81110091 0x23fc3c5824700e2 0xd9447880230e02 0x14dc00988ad074e) (w 0x5645e87b10062 0x5400bc98f1195 0xba00ac7b1117a 0x144014862b081e)) (q (w 0x22b423f83650202 0x4a428488f10026 0xc429b88bd11ea 0x400a81af09aa) (w 0x7c128808c803f 0x362c00a885f11d2 0xe6c01d800a803f 0x23c430684bb0662))) (q (q (w 0x142445e885f0032 0x4d400988ad002a 0x400f88cb11ea 0x1a4242866a8017) (w 0x369c201805f109a 0x2c3ea8039006a 0x14dc00988ad06ca 0x4d400a812910be)) (q (w 0x22b2005c03109e2 0x1ec400980250dc6 0xc0098476802b 0x2c22184d5036a) (w 0x21ca001c7b100ea 0x3c0ee8be509c6 0x19403784b70986 0x544568af701e6)))) (q (q (q (w 0xc46580130396 0x1ec447a800b0062 0x232001cd8b0002 0xc07e803115ee) (w 0x11a001c00b10be 0x2ebc45e400b809a 0x3e000800311ea 0xc3d880010441)) (q (w 0xc02b88f4802b 0xd9402540198002 0x1b84363853706fa 0x2c3ea8a490db6) (w 0x5400c800500f6 0x13c400988ad001e 0xc162889711ae 0x2c406d4003801a))) (q (q (w 0x4540ee807f041e 0x22f403e8083008e 0xc47087b100ea 0x2e744bf40059b16) (w 0x23c420688d7005a 0x22f4001800506de 0x6a005c00d0f62 0x2c3ea81a900b2)) (q (w 0x1034009836f06ca 0xfa447888d7026a 0x5c00680050006 0x1172002c8bd0f62) (w 0x133c0c681e50012 0x14094833b08fe 0xc47084510026 0x362c00088f5117a)))))) (q (q (q (q (w 0x235c0d78ab28013 0xdbc00488f1000a 0x2e00680030026 0x232c19680850f15) (w 0x235c009836f0016 0x1445e800311ea 0x4006800911e2 0x4c1f7836e8017)) (q (w 0x24478800b0faa 0x3400188d7000a 0x6f403089f8800b 0x1c0447f878b00e2) (w 0x235c23b8a5712ee 0x10a426a84430f62 0x14001801306de 0xec41d54009801a))) (q (q (w 0x12940d780d114ae 0x3f40d78c2f1152 0x24009836f0852 0x23a446b885f000a) (w 0x260068003026a 0x23d40018b6911c1 0x2600080091196 0x14005c3f711e1)) (q (w 0x4c1b788d70012 0x2382002c00d0006 0xc00288f501ce 0x23d2001c01d0002) (w 0x21dc59880018002 0xfcc47840058006 0x4a446b847f000a 0xc21980071196)))) (q (q (q (w 0x2412002c00d011a 0x295c36d89170322 0x10a4001887711ae 0x2c006808d0002) (w 0x235c00288bd01fa 0x23442f8003000e 0x40138005801a 0x3f406140098006)) (q (w 0x1e2c42f8009117a 0x6843ea80070022 0x4046800510ee 0x183c1ac40058006) (w 0x23841d388d6800f 0x14155800711e2 0x4046800310ee 0x1d001a))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  intro h20 h28 h30 h36 h44 h46 h58 h59 h62 h64 h79 h92 h100 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u94 := (R u30 Z1500 30)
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
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4007,(R u1 Z9 1),(R u1 Z9 1)⟩,Z936,(R u36 Z2016 36),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z293,Z4084,Z293,Z293⟩,(R u85 Z1171 85),(R u37 Z2287 37),Z3524⟩,⟨Z532,(R u62 (R u30 Z1520 30) 62),(R Z2565 u58 58),Z3759⟩,⟨(R u79 Z760 79),(R u36 Z1775 36),Z2823,Z3909⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4027 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1016,Z2053,(R Z3316 u126 126)⟩,⟨⟨Z404,Z4115,Z404,Z404⟩,Z1221,Z2383,Z3577⟩,⟨(R u79 Z556 79),(R u79 Z1585 79),(R Z2620 u59 59),Z3787⟩,⟨Z789,(R (R u36 Z1839 36) u44 44),Z2862,Z3929⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4045,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1065 85),(R Z2165 u105 105),Z3341⟩,⟨⟨Z471,Z4133,Z471,Z471⟩,(R (R Z1312 u28 28) u58 58),(R u79 Z2417 79),Z3652⟩,⟨Z598,(R (R Z1631 u28 28) u64 64),Z2678,Z3833⟩,⟨(R u79 Z810 79),Z1905,(R u57 Z2924 57),Z3947⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4064,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1130 21),(R (R Z2222 u105 105) u123 123),Z3437⟩,⟨⟨Z498,(R Z4151 u60 60),Z498,Z498⟩,(R u30 (R u21 Z1449 21) 30),Z2467,Z3712⟩,⟨(R u79 Z657 79),(R u36 Z1723 36),Z2766,Z3881⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1970 37),(R (R Z3103 u92 92) u123 123),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4012 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z957 u20 20),(R u36 Z2023 36),Z3296⟩,⟨⟨Z333,Z4088,Z333,Z333⟩,Z1191,(R (R Z2325 u105 105) u125 125),Z3547⟩,⟨Z541,Z1557,Z2594,Z3763⟩,⟨(R u79 Z764 79),Z1810,Z2837,Z3914⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4031 u20 20) u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1034,(R u57 Z2067 57),Z3321⟩,⟨⟨Z429,Z4119,Z429,Z429⟩,Z1225,Z2390,Z3603⟩,⟨Z565,(R u79 Z1589 79),(R (R Z2642 u113 113) u123 123),Z3810⟩,⟨Z793,(R (R u36 Z1844 36) u44 44),(R Z2884 u64 64),Z3933⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4050,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u30 (R u21 Z1078 21) 30),(R (R Z2193 u44 44) u59 59),Z3395⟩,⟨⟨Z475,Z4137,Z475,Z475⟩,Z1358,(R u79 Z2424 79),Z3658⟩,⟨(R Z612 u92 92),(R (R Z1655 u92 92) u94 94),Z2688,Z3854⟩,⟨Z815,(R u101 Z1932 101),(R u57 Z2928 57),Z3952⟩⟩,⟨⟨⟨Z175,Z4069,Z175,Z175⟩,(R u21 Z1141 21),Z2255,Z3473⟩,⟨⟨Z502,(R Z4156 u60 60),Z502,Z502⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2484,Z3718⟩,⟨(R u30 Z677 30),(R u36 Z1728 36),(R u62 Z2771 62),Z3885⟩,⟨Z883,Z1983,(R u57 Z3118 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4018 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,Z969,(R u36 Z2030 36),Z3300⟩,⟨⟨(R u79 Z344 79),Z4093,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1213,Z2368,Z3564⟩,⟨(R u79 Z545 79),Z1566,Z2604,Z3775⟩,⟨(R u79 Z771 79),(R Z1814 u100 100),Z2841,Z3920⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4036,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1039 u92 92),(R u57 Z2080 57),Z3326⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4124,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1231,(R Z2406 u15 15),Z3614⟩,⟨Z576,(R u79 Z1596 79),(R (R Z2646 u113 113) u123 123),Z3823⟩,⟨Z797,(R u101 Z1891 101),Z2899,(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4055,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u30 (R u21 Z1085 21) 30),Z2201,Z3422⟩,⟨⟨Z480,Z4142,Z480,Z480⟩,(R (R Z1366 u28 28) u59 59),(R u79 Z2428 79),Z3668⟩,⟨(R Z617 u92 92),Z1659,(R u37 (R u21 Z2716 21) 37),Z3873⟩,⟨Z819,(R u101 Z1936 101),(R u122 (R u121 Z2976 121) 122),Z3956⟩⟩,⟨⟨⟨Z184,Z4073,Z184,Z184⟩,(R u21 Z1145 21),Z2262,Z3496⟩,⟨⟨Z510,(R Z4162 u60 60),Z510,Z510⟩,(R u62 (R u30 Z1510 30) 62),(R u57 Z2490 57),Z3724⟩,⟨Z706,Z1756,(R Z2803 u126 126),(R Z3900 u20 20)⟩,⟨(R Z906 u20 20),(R u101 Z1988 101),Z3231,Z3998⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4023 u20 20),Z35,Z35⟩,Z982,Z2046,Z3310⟩,⟨⟨Z382,(R Z4098 u60 60),Z382,Z382⟩,Z1217,(R Z2378 u126 126),Z3570⟩,⟨(R u79 Z550 79),Z1580,(R Z2615 u59 59),Z3782⟩,⟨(R u79 Z775 79),(R u36 Z1825 36),Z2855,Z3924⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4041,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z2141 u44 44) u58 58),Z3333⟩,⟨⟨Z463,Z4128,Z463,Z463⟩,Z1256,Z2413,Z3618⟩,⟨(R (R Z589 u28 28) u44 44),Z1601,(R u36 Z2653 36),Z3828⟩,⟨(R u79 Z806 79),(R u101 Z1896 101),Z2909,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4059,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1109 85),(R (R Z2217 u105 105) u123 123),Z3432⟩,⟨⟨Z491,Z4147,Z491,Z491⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3689⟩,⟨(R u79 Z647 79),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),Z3877⟩,⟨Z823,Z1958,(R u122 Z3089 122),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z287,Z4078,Z287,Z287⟩,(R u85 Z1166 85),(R Z2271 u100 100),Z3517⟩,⟨Z520,(R u62 (R u30 Z1515 30) 62),Z2548,Z3739⟩,⟨(R Z721 u94 94),(R u36 Z1770 36),Z2812,Z3904⟩,⟨Z924,(R u101 Z1998 101),(R (R Z3236 u59 59) u64 64),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4009,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z953,(R u36 Z2017 36),(R Z3261 u125 125)⟩,⟨⟨(R Z296 u69 69),Z4085,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1180,(R Z2299 u46 46),Z3525⟩,⟨(R Z533 u15 15),(R u30 Z1521 30),(R Z2566 u58 58),Z3760⟩,⟨(R u79 Z761 79),Z1782,Z2824,Z3910⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4028 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1021,Z2057,Z3317⟩,⟨⟨Z405,Z4116,Z405,Z405⟩,Z1222,Z2385,Z3578⟩,⟨(R u79 Z557 79),Z1586,Z2630,Z3789⟩,⟨Z790,(R (R u36 Z1840 36) u44 44),(R Z2880 u64 64),Z3930⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4046,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1069 85),Z2170,Z3351⟩,⟨⟨Z472,Z4134,Z472,Z472⟩,(R (R (R Z1335 u89 89) u92 92) u94 94),(R u79 Z2418 79),Z3653⟩,⟨Z600,Z1641,Z2680,Z3835⟩,⟨(R u79 Z811 79),(R u37 Z1908 37),(R u57 Z2925 57),Z3948⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4065,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1131 21),Z2250,Z3439⟩,⟨⟨Z499,Z4153,Z499,Z499⟩,(R u21 Z1458 21),Z2473,Z3713⟩,⟨(R u79 Z660 79),(R u36 Z1724 36),(R u62 Z2767 62),Z3882⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1971 37),(R u62 (R u57 Z3106 57) 62),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4015,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z959 u20 20),Z2025,Z3297⟩,⟨⟨(R u79 Z334 79),Z4089,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1197,Z2356,Z3550⟩,⟨Z542,Z1558,Z2598,Z3764⟩,⟨(R u79 Z766 79),Z1811,Z2838,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4033 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1036 u92 92),(R u57 Z2070 57),Z3322⟩,⟨⟨(R u65 Z434 65),Z4120,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1226,Z2394,Z3608⟩,⟨Z566,(R u79 Z1591 79),(R Z2643 u113 113),Z3816⟩,⟨Z794,(R u37 (R Z1888 u5 5) 37),(R Z2885 u64 64),Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4051,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1080 21),(R (R Z2194 u44 44) u59 59),Z3410⟩,⟨⟨Z477,(R Z4138 u60 60),Z477,Z477⟩,(R (R Z1363 u28 28) u59 59),Z2425,Z3661⟩,⟨(R Z614 u92 92),(R Z1656 u94 94),Z2691,Z3861⟩,⟨Z816,(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3953⟩⟩,⟨⟨⟨Z178,Z4070,Z178,Z178⟩,(R u21 Z1142 21),Z2256,Z3488⟩,⟨⟨Z503,(R Z4157 u60 60),Z503,Z503⟩,(R u30 Z1503 30),Z2485,Z3719⟩,⟨(R u30 Z683 30),Z1729,Z2776,Z3886⟩,⟨Z901,(R u101 Z1985 101),(R u62 (R u30 Z3167 30) 62),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4019 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,Z2031,Z3307⟩,⟨⟨(R Z349 u69 69),Z4095,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1214,Z2370,Z3566⟩,⟨Z546,Z1571,Z2606,Z3776⟩,⟨(R u79 Z772 79),(R u36 Z1819 36),Z2849,Z3921⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4037,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1040 u92 92),Z2117,Z3327⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,(R u57 Z1239 57),Z2409,Z3615⟩,⟨(R Z586 u28 28),Z1597,Z2647,Z3825⟩,⟨(R Z801 u15 15),(R u101 Z1892 101),Z2906,Z3939⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4056,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),Z2203,Z3424⟩,⟨⟨Z486,Z4143,Z486,Z486⟩,(R Z1367 u59 59),Z2429,Z3670⟩,⟨Z618,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37),Z3874⟩,⟨Z820,(R u101 Z1938 101),(R u122 (R u121 Z2980 121) 122),Z3957⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4074,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1154,Z2265,Z3500⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,(R u30 Z1512 30),Z2511,Z3733⟩,⟨(R Z718 u94 94),(R Z1760 u100 100),(R Z2804 u126 126),Z3901⟩,⟨Z920,(R u101 Z1995 101),(R (R Z3232 u59 59) u64 64),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4024 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,Z983,Z2047,(R Z3311 u126 126)⟩,⟨⟨Z400,Z4101,Z400,Z400⟩,Z1218,(R Z2380 u126 126),Z3572⟩,⟨(R u79 Z551 79),(R u79 Z1582 79),(R Z2616 u59 59),Z3783⟩,⟨(R u79 Z776 79),(R u36 Z1831 36),Z2856,Z3925⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4042,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1060 85),(R (R Z2142 u46 46) u58 58),Z3335⟩,⟨⟨Z466,Z4129,Z466,Z466⟩,Z1288,Z2414,Z3619⟩,⟨(R (R Z590 u28 28) u44 44),Z1606,(R u36 Z2659 36),Z3829⟩,⟨(R u79 Z807 79),(R u101 Z1898 101),Z2910,Z3944⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4060,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1112 85),(R Z2218 u105 105),Z3433⟩,⟨⟨Z492,Z4148,Z492,Z492⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3707⟩,⟨(R u79 Z648 79),(R u101 (R u65 Z1692 65) 101),Z2753,Z3878⟩,⟨Z830,(R u37 Z1960 37),(R u122 Z3090 122),(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z288,Z4081,Z288,Z288⟩,(R u85 Z1167 85),(R Z2273 u100 100),Z3519⟩,⟨Z521,(R u62 (R u30 Z1516 30) 62),Z2554,Z3752⟩,⟨(R Z723 u94 94),(R u36 Z1771 36),Z2813,Z3905⟩,⟨Z925,(R u101 Z2000 101),Z3246,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4010,(R u65 Z19 65),(R u65 Z19 65)⟩,Z954,Z2019,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4086,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1182,(R u101 Z2311 101),Z3540⟩,⟨(R Z534 u15 15),Z1553,(R Z2567 u58 58),Z3761⟩,⟨(R u79 Z762 79),Z1808,Z2829,Z3911⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4029 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1025,(R Z2058 u100 100),Z3318⟩,⟨⟨(R u1 Z408 1),Z4117,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1223,Z2387,Z3579⟩,⟨Z558,(R u79 Z1587 79),Z2639,Z3791⟩,⟨Z791,(R (R u36 Z1842 36) u44 44),(R Z2881 u64 64),Z3931⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4047 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2188,Z3378⟩,⟨⟨Z473,Z4135,Z473,Z473⟩,Z1341,Z2420,Z3654⟩,⟨Z606,(R (R Z1653 u92 92) u94 94),Z2682,Z3840⟩,⟨(R u79 Z813 79),(R u37 Z1911 37),(R u57 Z2926 57),Z3950⟩⟩,⟨⟨⟨Z172,Z4066,Z172,Z172⟩,(R u21 Z1133 21),Z2252,Z3443⟩,⟨⟨Z500,Z4154,Z500,Z500⟩,(R u21 Z1461 21),Z2482,Z3715⟩,⟨(R Z669 u69 69),(R u36 Z1726 36),(R u62 Z2768 62),Z3883⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1972 37),(R u62 (R u57 Z3111 57) 62),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4016,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,(R u36 Z2028 36),Z3298⟩,⟨⟨(R u79 Z335 79),Z4090,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1202,Z2359,Z3557⟩,⟨(R u79 Z543 79),Z1560,Z2600,Z3769⟩,⟨(R u79 Z767 79),(R Z1812 u100 100),Z2839,Z3917⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4034,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1037 u92 92),(R u57 Z2074 57),Z3323⟩,⟨⟨(R u65 Z437 65),(R Z4121 u60 60),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1227,Z2399,Z3610⟩,⟨Z567,Z1592,(R (R Z2644 u113 113) u123 123),Z3817⟩,⟨Z795,(R u101 Z1889 101),Z2894,Z3935⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4052,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u30 (R u21 Z1081 21) 30),(R (R Z2195 u44 44) u59 59),Z3412⟩,⟨⟨Z478,Z4140,Z478,Z478⟩,(R (R Z1364 u28 28) u59 59),(R u79 Z2426 79),Z3663⟩,⟨(R Z615 u92 92),(R Z1657 u92 92),(R Z2696 u100 100),Z3866⟩,⟨Z817,(R u101 Z1934 101),(R u122 (R u121 Z2974 121) 122),Z3954⟩⟩,⟨⟨⟨Z179,Z4071,Z179,Z179⟩,(R u21 Z1143 21),Z2259,Z3491⟩,⟨⟨Z504,Z4160,Z504,Z504⟩,(R u62 (R u30 Z1504 30) 62),Z2486,Z3721⟩,⟨Z698,Z1732,Z2792,Z3896⟩,⟨Z903,(R u101 Z1986 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4020 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,Z971,Z2035,Z3308⟩,⟨⟨Z353,Z4096,Z353,Z353⟩,Z1215,Z2373,Z3568⟩,⟨Z547,(R Z1574 u15 15),Z2607,Z3778⟩,⟨(R u79 Z773 79),(R u36 Z1822 36),Z2850,(R Z3922 u20 20)⟩⟩,⟨⟨⟨Z87,Z4039,Z87,Z87⟩,(R Z1041 u92 92),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3328⟩,⟨⟨Z460,Z4126,Z460,Z460⟩,(R u57 Z1248 57),Z2411,Z3616⟩,⟨(R Z587 u44 44),(R u79 Z1598 79),Z2648,Z3826⟩,⟨(R u79 Z804 79),(R u101 Z1894 101),Z2907,Z3941⟩⟩,⟨⟨⟨Z139,Z4057,Z139,Z139⟩,(R u85 Z1106 85),Z2205,Z3427⟩,⟨⟨Z488,Z4144,Z488,Z488⟩,(R (R Z1388 u89 89) u92 92),Z2435,Z3675⟩,⟨(R (R Z639 u5 5) u15 15),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2720 21) 37),Z3875⟩,⟨Z821,(R u101 Z1940 101),(R u122 (R u121 Z2981 121) 122),(R Z3958 u60 60)⟩⟩,⟨⟨⟨Z284,Z4075,Z284,Z284⟩,(R u85 Z1156 85),Z2268,Z3501⟩,⟨⟨Z515,(R Z4166 u60 60),Z515,Z515⟩,(R u62 (R u30 Z1513 30) 62),Z2541,Z3735⟩,⟨Z719,(R Z1761 u100 100),Z2806,Z3902⟩,⟨Z922,(R u101 Z1996 101),(R (R Z3233 u59 59) u64 64),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4025 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,Z985,Z2051,(R Z3312 u126 126)⟩,⟨⟨Z401,Z4102,Z401,Z401⟩,Z1219,(R Z2381 u126 126),Z3574⟩,⟨Z554,Z1583,(R Z2618 u59 59),Z3784⟩,⟨Z777,(R u36 Z1834 36),Z2858,Z3926⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1061 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3337⟩,⟨⟨Z469,(R Z4130 u60 60),Z469,Z469⟩,(R u30 Z1294 30),(R u79 Z2415 79),Z3620⟩,⟨(R (R Z591 u28 28) u44 44),(R u30 Z1608 30),Z2675,Z3830⟩,⟨(R u79 Z808 79),(R u101 Z1901 101),Z2911,Z3945⟩⟩,⟨⟨⟨Z152,Z4061,Z152,Z152⟩,(R Z1128 u94 94),(R (R Z2219 u105 105) u123 123),Z3434⟩,⟨⟨Z496,Z4149,Z496,Z496⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2460 u44 44) u64 64),Z3708⟩,⟨Z650,(R u101 (R u65 Z1698 65) 101),(R u62 Z2764 62),Z3879⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1961 37),(R u122 Z3092 122),Z3983⟩⟩,⟨⟨⟨Z290,Z4082,Z290,Z290⟩,(R u85 Z1168 85),(R Z2274 u100 100),Z3521⟩,⟨Z522,(R u62 (R u30 Z1518 30) 62),(R Z2562 u58 58),Z3756⟩,⟨(R u79 Z751 79),(R u36 Z1773 36),Z2814,Z3907⟩,⟨Z926,Z2009,(R (R Z3258 u123 123) u125 125),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4011 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z956,(R u36 Z2022 36),Z3295⟩,⟨⟨(R u79 Z331 79),Z4087,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1190,(R u101 Z2317 101),Z3546⟩,⟨(R u79 Z539 79),Z1554,(R Z2590 u113 113),Z3762⟩,⟨(R u79 Z763 79),Z1809,Z2830,Z3913⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4030 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1031,(R Z2060 u100 100),Z3319⟩,⟨⟨(R u1 Z411 1),Z4118,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1224,Z2388,Z3598⟩,⟨Z562,Z1588,(R (R Z2641 u113 113) u123 123),Z3792⟩,⟨Z792,(R (R u36 Z1843 36) u44 44),(R Z2883 u64 64),Z3932⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4049,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R (R Z2191 u44 44) u59 59),Z3385⟩,⟨⟨Z474,Z4136,Z474,Z474⟩,Z1353,(R u79 Z2421 79),Z3656⟩,⟨Z609,(R (R Z1654 u92 92) u94 94),Z2686,Z3841⟩,⟨Z814,(R Z1931 u46 46),(R u57 Z2927 57),Z3951⟩⟩,⟨⟨⟨Z173,Z4068,Z173,Z173⟩,(R u21 Z1140 21),Z2253,Z3447⟩,⟨⟨Z501,Z4155,Z501,Z501⟩,(R u85 Z1487 85),Z2483,Z3716⟩,⟨Z671,(R u36 Z1727 36),(R u62 Z2770 62),Z3884⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1974 37),(R u57 Z3117 57),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4017 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,Z968,(R u36 Z2029 36),Z3299⟩,⟨⟨(R u79 Z343 79),Z4092,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1203 u20 20),Z2362,Z3563⟩,⟨(R u79 Z544 79),Z1562,Z2601,Z3774⟩,⟨(R u79 Z770 79),(R Z1813 u100 100),Z2840,Z3918⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4035,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1038,(R u57 Z2076 57),Z3325⟩,⟨⟨(R u65 Z443 65),Z4123,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1228,(R Z2404 u15 15),Z3613⟩,⟨Z570,(R u79 Z1595 79),(R Z2645 u123 123),Z3820⟩,⟨Z796,(R u101 Z1890 101),Z2896,Z3936⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4054,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1083 21),(R Z2196 u59 59),Z3415⟩,⟨⟨Z479,Z4141,Z479,Z479⟩,(R (R Z1365 u28 28) u59 59),(R u79 Z2427 79),Z3665⟩,⟨(R Z616 u92 92),(R (R Z1658 u92 92) u94 94),(R u37 (R u21 Z2710 21) 37),Z3868⟩,⟨Z818,(R u101 Z1935 101),(R u122 (R u121 Z2975 121) 122),Z3955⟩⟩,⟨⟨⟨Z181,Z4072,Z181,Z181⟩,(R u21 Z1144 21),Z2261,Z3495⟩,⟨⟨Z509,Z4161,Z509,Z509⟩,(R u62 (R u30 Z1507 30) 62),Z2487,Z3722⟩,⟨Z702,Z1737,Z2795,Z3899⟩,⟨(R Z904 u20 20),(R u101 Z1987 101),Z3211,Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4021 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z972,Z2045,Z3309⟩,⟨⟨Z378,(R Z4097 u60 60),Z378,Z378⟩,Z1216,(R Z2376 u126 126),Z3569⟩,⟨Z548,(R Z1577 u15 15),Z2613,Z3780⟩,⟨(R u79 Z774 79),(R u36 Z1824 36),Z2851,Z3923⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,(R u21 Z1050 21),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3331⟩,⟨⟨Z462,Z4127,Z462,Z462⟩,(R u57 Z1251 57),(R u79 Z2412 79),Z3617⟩,⟨(R (R Z588 u28 28) u44 44),(R u79 Z1599 79),(R u36 Z2650 36),Z3827⟩,⟨(R u79 Z805 79),(R u101 Z1895 101),Z2908,Z3942⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,(R u85 Z1108 85),Z2214,Z3428⟩,⟨⟨Z489,(R Z4145 u60 60),Z489,Z489⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2444,Z3680⟩,⟨(R u79 Z645 79),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2736 85) 101),Z3876⟩,⟨Z822,(R u101 Z1941 101),(R u122 (R u121 Z2982 121) 122),Z3960⟩⟩,⟨⟨⟨Z285,(R Z4076 u60 60),Z285,Z285⟩,(R u85 Z1159 85),(R Z2270 u100 100),Z3505⟩,⟨Z516,(R u30 Z1514 30),Z2547,Z3737⟩,⟨(R Z720 u94 94),Z1765,Z2811,Z3903⟩,⟨Z923,(R u101 Z1997 101),(R (R Z3234 u59 59) u64 64),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4026 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,Z988,Z2052,(R Z3314 u126 126)⟩,⟨⟨Z403,Z4114,Z403,Z403⟩,Z1220,Z2382,Z3575⟩,⟨(R u79 Z555 79),Z1584,(R Z2619 u59 59),Z3786⟩,⟨Z788,(R u36 Z1837 36),Z2859,Z3927⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),Z2154,Z3339⟩,⟨⟨Z470,Z4132,Z470,Z470⟩,(R u30 Z1305 30),Z2416,Z3632⟩,⟨Z595,(R u30 Z1609 30),Z2677,Z3832⟩,⟨(R u79 Z809 79),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z3946⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4062 u60 60),(R u36 Z156 36),(R u36 Z156 36)⟩,Z1129,(R (R Z2220 u105 105) u123 123),Z3436⟩,⟨⟨Z497,Z4150,Z497,Z497⟩,Z1447,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3710⟩,⟨(R u79 Z656 79),Z1712,Z2765,Z3880⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1969 37),Z3095,Z3984⟩⟩,⟨⟨⟨Z291,Z4083,Z291,Z291⟩,(R u85 Z1170 85),(R Z2275 u100 100),Z3522⟩,⟨Z528,(R u62 (R u30 Z1519 30) 62),(R Z2563 u58 58),Z3758⟩,⟨(R u79 Z756 79),(R u36 Z1774 36),Z2815,Z3908⟩,⟨Z934,Z2011,(R (R Z3259 u123 123) u125 125),Z4006⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
