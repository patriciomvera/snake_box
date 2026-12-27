import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2722680 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123157382692916) (lf 155653) (lf 155653)) (lf 10994736881380318609442) (lf 14295802005) (lf 17249067257)) (node (node (lf 1155085) (lf 14362173526) (lf 1155085) (lf 1155085)) (lf 3557072917) (lf 53332690001951) (lf 3244363)) (node (lf 99516339626117) (lf 140200551768223) (lf 9076870067985174806694) (lf 3383707)) (node (lf 86441664369572614550798358) (lf 1925325) (lf 1007667) (lf 11275583518))) (node (node (node (lf 2483134469) (lf 876598) (lf 2483134469) (lf 2483134469)) (lf 3020201997) (lf 14430150857) (lf 3482023)) (node (node (lf 96216999387271) (lf 138553766936676) (lf 96216999387271) (lf 96216999387271)) (lf 11437260579116744491030) (lf 140202699579551) (lf 3539287)) (node (lf 87421443301523) (lf 811075) (lf 1117020816129425608) (lf 116557896908816)) (node (lf 53328528777233) (lf 15906611405) (lf 16712130775) (lf 12080021539))) (node (node (node (lf 4765048839) (lf 15436636262) (lf 4765048839) (lf 4765048839)) (lf 12819243183) (lf 15101141145) (lf 3195173)) (node (lf 1204243) (lf 1548349) (lf 15504023779) (lf 3506533)) (node (lf 10330320810210796666888) (lf 7822338331541218279556) (lf 8389500973) (lf 10201096216)) (node (lf 99517413531813) (lf 13893165199) (lf 16980598971) (lf 15435874339))) (node (node (node (lf 92918464454791) (lf 1925320) (lf 92918464454791) (lf 92918464454791)) (lf 11879686313) (lf 16846119067) (lf 3359031)) (node (lf 46732801155093) (lf 103915996946589) (lf 61029942616135) (lf 3408249)) (node (lf 981886983952629915) (lf 7896134315035445444742) (lf 140203773452463) (lf 98966515908636)) (node (lf 127005338443943) (lf 5839167571) (lf 1153060608667254972) (lf 14228455508)))) (node (node (node (node (lf 1106053) (lf 15772057652) (lf 1106053) (lf 1106053)) (lf 1925293) (lf 1540282755446358086) (lf 17249050849)) (node (node (lf 86321394720901) (lf 139652339056726) (lf 86321394720901) (lf 86321394720901)) (lf 99517816152213) (lf 69825364451415) (lf 3440973)) (node (lf 7822122132367603810436) (lf 17248542897) (lf 8121032807) (lf 3539327)) (node (lf 105014031999119) (lf 1794243) (lf 2056439) (lf 13087522846))) (node (node (node (lf 10000343173) (lf 17046683702) (lf 10000343173) (lf 10000343173)) (lf 12685025453) (lf 16711950551) (lf 3211529)) (node (node (lf 113810124955783) (lf 136354877866086) (lf 113810124955783) (lf 113810124955783)) (lf 8120606745) (lf 1843297) (lf 3408225)) (node (lf 118207768879239) (lf 1859779) (lf 909419) (lf 126453501706256)) (node (lf 303139) (lf 5436465223) (lf 2039929) (lf 1597475))) (node (node (node (lf 10134610055) (lf 16643981379) (lf 10134610055) (lf 10134610055)) (lf 16040452263) (lf 1008923978503880856) (lf 3162411)) (node (lf 12013707411) (lf 11658617006051033448476) (lf 13134568226422340206660) (lf 3457383)) (node (lf 84122707067016) (lf 1630279) (lf 1135037413930598572) (lf 117657945423896)) (node (lf 125905424130181) (lf 1712209) (lf 9372081034554964132026) (lf 1925283))) (node (node (node (lf 110512261111943) (lf 117661971955796) (lf 110512261111943) (lf 110512261111943)) (lf 797232803100295312) (lf 139103053717661) (lf 3178813)) (node (lf 83417800140907063963435012) (lf 69823216705591) (lf 13208364209916567142438) (lf 3506553)) (node (lf 33537051025429) (lf 13490512009) (lf 7449976937) (lf 116558702215196)) (node (lf 1035923583015338118) (lf 5839151123) (lf 1720444884831944766) (lf 15436415078)))) (node (node (node (node (lf 1204359) (lf 548918) (lf 1204359) (lf 1204359)) (lf 1532067) (lf 12617996332616565440534) (lf 3187075)) (node (node (lf 112711552868493) (lf 15772418144) (lf 112711552868493) (lf 112711552868493)) (lf 99517749035156) (lf 69825364418591) (lf 3473749)) (node (lf 47830836387863) (lf 17181425852) (lf 128108608659625) (lf 9663963152)) (node (lf 999903581552459918) (lf 7315529805) (lf 2056403) (lf 123155906297886))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (lf 15906218149) (lf 16711868569) (lf 3211543)) (node (node (lf 1187857) (lf 16644923512) (lf 1187857) (lf 1187857)) (lf 12685107355) (lf 1585320401457250336) (lf 3514795)) (node (lf 963853893275631750) (lf 11953868503918561476612) (lf 1958123) (lf 139647641436176)) (node (lf 1351843) (lf 7449731143) (lf 2056315) (lf 14227767331))) (node (node (node (lf 13355901063) (lf 17046683715) (lf 13355901063) (lf 13355901063)) (lf 8781505959783715618958) (lf 1117015867118911640) (lf 3326251)) (node (lf 14161240211) (lf 103916399665309) (lf 13134568226422339960868) (lf 3441009)) (node (lf 87421711769747) (lf 12027664488512300269574) (lf 8523735143) (lf 10201423896)) (node (lf 6641602578041397330052) (lf 5436448785) (lf 208915598884924) (lf 16912769148))) (node (node (node (lf 110511187370117) (lf 14227955796) (lf 110511187370117) (lf 110511187370117)) (lf 12550840499) (lf 9298167940976811278492) (lf 3178821)) (node (lf 117108525670547) (lf 69823216672799) (lf 127008828350631) (lf 3375485)) (node (lf 10478020865789331144716) (lf 14027399305) (lf 7315726417) (lf 126454307012636)) (node (lf 97318121808009) (lf 8043744303020015894674) (lf 9445881521099734106334) (lf 16912810108)))) (node (node (node (node (lf 1597587) (lf 14362001462) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 14430036119) (lf 3326211)) (node (node (lf 1171471) (lf 126459138850916) (lf 1171471) (lf 1171471)) (lf 3691307031) (lf 140202699612375) (lf 3408215)) (node (lf 30238650327047) (lf 1597507) (lf 136904835899593) (lf 9664118800)) (node (lf 53328528793625) (lf 14027432077) (lf 1728691) (lf 138549069316126))) (node (node (node (lf 7231862348606289805445) (lf 15033983072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 16711852233) (lf 3522845)) (node (node (lf 7674638247921714299016) (lf 17047576702) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16845889723) (lf 1153045214564942032) (lf 3375461)) (node (lf 18143619768341) (lf 125907571875973) (lf 8389501029) (lf 10939990040)) (node (lf 1351717) (lf 16040730831) (lf 8523833435) (lf 15033172003))) (node (node (node (lf 13745036271623) (lf 15034024032) (lf 13745036271623) (lf 13745036271623)) (lf 1369121227842879504) (lf 14967087323) (lf 3326257)) (node (lf 46731190509587) (lf 16980091061) (lf 1044961022799544484) (lf 3391859)) (node (lf 102815008776339) (lf 118210990497927) (lf 8523735087) (lf 139648178307096)) (node (lf 56628540203047) (lf 1008921229322191048) (lf 1153060609606910172) (lf 1376310))) (node (node (node (lf 110512261177481) (lf 139652204838996) (lf 110512261177481) (lf 110512261177481)) (lf 1482805) (lf 69825498701915) (lf 3227975)) (node (lf 117108525703317) (lf 12819226783) (lf 9076870068535266394278) (lf 3473789)) (node (lf 990895282651873428) (lf 12175328519692063703106) (lf 1657385142991847472) (lf 138548935098396)) (node (lf 1044931881915957412) (lf 1531270608053633044) (lf 9445881518900173848766) (lf 13087703092))))) (node (node (node (node (node (lf 155655) (lf 125356405981236) (lf 155655) (lf 155655)) (lf 1433773) (lf 990909030104334484) (lf 17249067233)) (node (node (lf 24740957921293) (lf 15772336214) (lf 24740957921293) (lf 24740957921293)) (lf 33538661720085) (lf 69825498701903) (lf 3260747)) (node (lf 117108525670533) (lf 1144019321196232862) (lf 1908841) (lf 3408255)) (node (lf 86441664369572614550765582) (lf 1695939) (lf 811091) (lf 98966650126366))) (node (node (node (lf 4630618117) (lf 1925174) (lf 4630618117) (lf 4630618117)) (lf 7315365933) (lf 16711868629) (lf 3514795)) (node (node (lf 113809185431687) (lf 139653278580836) (lf 113809185431687) (lf 113809185431687)) (lf 3691421721) (lf 140202699514015) (lf 3211615)) (node (lf 118207768879251) (lf 1614019) (lf 1049465172316979368) (lf 117657408552976)) (node (lf 53328528744465) (lf 14832738445) (lf 17114783975) (lf 12080930868))) (node (node (node (lf 9597689991) (lf 1925187) (lf 9597689991) (lf 9597689991)) (lf 16040468655) (lf 16711950489) (lf 3227941)) (node (lf 1543675923) (lf 68723570860061) (lf 8634112179769926238370) (lf 3359079)) (node (lf 10268893333) (lf 8412634141899923931268) (lf 68726792429645) (lf 13087473688)) (node (lf 125905692598437) (lf 16040845519) (lf 17114816731) (lf 15436374118))) (node (node (node (lf 110510650499207) (lf 16644636792) (lf 110510650499207) (lf 110510650499207)) (lf 97318390276241) (lf 9224371956933029675162) (lf 3506487)) (node (lf 46731190509573) (lf 139100905971885) (lf 13208364209916567371846) (lf 3424633)) (node (lf 981886983818403986) (lf 8486430125394151096454) (lf 140203773255855) (lf 10469425180)) (node (lf 127004935774343) (lf 6107603027) (lf 2089087) (lf 14362673238)))) (node (node (node (node (lf 1204357) (lf 136351522422836) (lf 1204357) (lf 1204357)) (lf 1433763) (lf 1540282755446358038) (lf 17249018081)) (node (node (lf 95117487743109) (lf 125359358771296) (lf 95117487743109) (lf 95117487743109)) (lf 103915996881045) (lf 52232909938719) (lf 3375445)) (node (lf 7822230220957683957892) (lf 17248526513) (lf 8121032805) (lf 83572547584016)) (node (lf 855771350710796430) (lf 1925339) (lf 2023651) (lf 13423067166))) (node (node (node (lf 11074084997) (lf 1638467) (lf 11074084997) (lf 11074084997)) (lf 15906250925) (lf 15101255833) (lf 3326221)) (node (node (lf 113811198828687) (lf 138553901154406) (lf 113811198828687) (lf 113811198828687)) (lf 171527438237720) (lf 53332689952801) (lf 3440993)) (node (lf 118208171532435) (lf 1613893) (lf 876643) (lf 15771762704)) (node (lf 319523) (lf 6376005711) (lf 25233924200) (lf 1335363))) (node (node (node (lf 11208351879) (lf 16644595832) (lf 11208351879) (lf 11208351879)) (lf 12819226767) (lf 1117015867253227672) (lf 3195179)) (node (lf 14161191059) (lf 12685107381) (lf 13134568226422340206628) (lf 3285391)) (node (lf 1269787) (lf 56630687948871) (lf 1067481769849749676) (lf 123155503644696)) (node (lf 99517413499013) (lf 6510223439) (lf 2072701) (lf 16643981347))) (node (node (node (lf 92918464454789) (lf 123159530176596) (lf 92918464454789) (lf 92918464454789)) (lf 1466419) (lf 139103053652125) (lf 3309887)) (node (lf 86321931657363) (lf 69823216705567) (lf 131407277777123) (lf 3539321)) (node (lf 33537319477269) (lf 14027399365) (lf 7449976913) (lf 117658213859356)) (node (lf 97318121824421) (lf 14295916691) (lf 1720444884026638398) (lf 1376363)))) (node (node (node (node (lf 1335431) (lf 1597494) (lf 1335431) (lf 1335431)) (lf 1925307) (lf 14430134471) (lf 3195139)) (node (node (lf 774704907479523460) (lf 136354475212896) (lf 774704907479523460) (lf 774704907479523460)) (lf 103366241058964) (lf 105785658228184424664121374) (lf 3490133)) (node (lf 30238247673863) (lf 140750240579760) (lf 136904835915977) (lf 10939924496)) (node (lf 999903581552427150) (lf 7315497029) (lf 2056371) (lf 125354929586206))) (node (node (node (lf 11074183301) (lf 14362001475) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 15101239497) (lf 3408153)) (node (node (lf 97316511015049) (lf 16912449643) (lf 97316511015049) (lf 97316511015049)) (lf 16845873339) (lf 193520556703776) (lf 3539297)) (node (lf 963857191877664902) (lf 11953940561512599404548) (lf 1925347) (lf 85772107743256)) (node (lf 1368227) (lf 7449862223) (lf 8523849851) (lf 14228414548))) (node (node (node (lf 13356032135) (lf 17047249022) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 1794139) (lf 3506477)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 130307497435301) (lf 3457393)) (node (lf 102815008792731) (lf 12027736546106338197510) (lf 7449927759) (lf 15771828248)) (node (lf 8412490009117514285188) (lf 6510223377) (lf 1711436586065690684) (lf 17046683683))) (node (node (node (lf 110512261111941) (lf 15772319828) (lf 110512261111941) (lf 110512261111941)) (lf 12148170899) (lf 9298167940976408625308) (lf 3227973)) (node (lf 117110136283283) (lf 11732412989545260630046) (lf 131407143297191) (lf 3391869)) (node (lf 10478020867438799912972) (lf 8560226109437932765320) (lf 1657385143260479568) (lf 10469859356)) (node (lf 128104984289445) (lf 1744981) (lf 9445881521099734106302) (lf 17047027838)))) (node (node (node (node (lf 873787397950718084) (lf 15033172022) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 122609976533143) (lf 3350935)) (node (node (lf 25840603766799) (lf 15301697636) (lf 25840603766799) (lf 25840603766799)) (lf 34638307680295) (lf 122610245099679) (lf 3424599)) (node (lf 47832447049751) (lf 565315) (lf 136904835899561) (lf 9664225296)) (node (lf 53328528793617) (lf 14832738501) (lf 1126035161941164210) (lf 139648580960286))) (node (node (node (lf 1105927) (lf 15301640259) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 14295834777) (lf 3522847)) (node (node (lf 936845489248256140) (lf 138555109113976) (lf 936845489248256140) (lf 936845489248256140)) (lf 12550824091) (lf 1859683) (lf 3391845)) (node (lf 1677910037) (lf 125908377247941) (lf 7315693645) (lf 11275534360)) (node (lf 55528894341157) (lf 14027448463) (lf 8523833403) (lf 15033720928))) (node (node (node (lf 13745036271621) (lf 15302459492) (lf 13745036271621) (lf 13745036271621)) (lf 11879702697) (lf 14832853147) (lf 3424565)) (node (lf 46732801122323) (lf 12684992669) (lf 1062975421309026468) (lf 3506547)) (node (lf 120407194820755) (lf 127007083520135) (lf 69826438291535) (lf 86871887822876)) (node (lf 56628540137479) (lf 1008921229322158224) (lf 1153060609606910140) (lf 1376323))) (node (node (node (lf 110512261243017) (lf 123159664394326) (lf 110512261243017) (lf 110512261243017)) (lf 33538661834773) (lf 53332690034719) (lf 3342663)) (node (lf 99516071190661) (lf 17114325167) (lf 8781695141208057757862) (lf 3506557)) (node (lf 990895282651873420) (lf 1695949) (lf 1657384043480219696) (lf 139648446742556)) (node (lf 1044928033423917192) (lf 1531270608053633044) (lf 9408965512754617893054) (lf 13423247412))))) (node (node (node (node (node (lf 548871) (lf 126455917625396) (lf 548871) (lf 548871)) (lf 1417379) (lf 1761367) (lf 141304224751841)) (node (node (lf 42333143965709) (lf 136353804124246) (lf 42333143965709) (lf 42333143965709)) (lf 11363464594523139899412) (lf 53332689936415) (lf 3293515)) (node (lf 117110136348821) (lf 12819341489) (lf 7047274597) (lf 3441023)) (node (lf 86441664369572064459407374) (lf 1794255) (lf 679987) (lf 10603642910))) (node (node (node (lf 4630683653) (lf 16643981366) (lf 4630683653) (lf 4630683653)) (lf 90673421238059478307602444) (lf 14430150809) (lf 3547567)) (node (node (lf 96217938927759) (lf 15435915366) (lf 96217938927759) (lf 96217938927759)) (lf 8120623157) (lf 9371954918371161194702) (lf 3318163)) (node (lf 87421443301511) (lf 1630403) (lf 1925227) (lf 123154966773776)) (node (lf 10625473221738958618640) (lf 15906480269) (lf 17114783959) (lf 442403))) (node (node (node (lf 11208302727) (lf 1597547) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 16711753881) (lf 3326245)) (node (lf 10134659219) (lf 68723570810909) (lf 1876069) (lf 3408231)) (node (lf 10268893321) (lf 8412670170696942895236) (lf 68726792429613) (lf 13423018008)) (node (lf 99517145063557) (lf 14966972559) (lf 17114816699) (lf 1925155))) (node (node (node (lf 92919001325703) (lf 16913072252) (lf 92919001325703) (lf 92919001325703)) (lf 11879686289) (lf 139103053766813) (lf 3522871)) (node (lf 46732801187861) (lf 139100905971869) (lf 13208364209916567371814) (lf 3449251)) (node (lf 981886983952621714) (lf 13490512069) (lf 1076488969238724782) (lf 10469531676)) (node (lf 127005338427527) (lf 5704933395) (lf 1720444884832075870) (lf 15033761888)))) (node (node (node (node (lf 1335429) (lf 138550545711156) (lf 1335429) (lf 1335429)) (lf 1532079) (lf 1540278906820018198) (lf 1157564759124410592)) (node (node (lf 95118293082253) (lf 126458870415456) (lf 95118293082253) (lf 95118293082253)) (lf 103366241173668) (lf 69825364418639) (lf 3391829)) (node (lf 1237015) (lf 12752224432) (lf 136904835916005) (lf 85771570872336)) (node (lf 999886538786652302) (lf 1053962173398220994) (lf 2023603) (lf 116558836432926))) (node (node (node (lf 13221568645) (lf 1638595) (lf 13221568645) (lf 13221568645)) (lf 12684992677) (lf 16711868617) (lf 3244303)) (node (node (lf 927837190414786694) (lf 139653412798566) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228358203) (lf 193520556818512) (lf 3473761)) (node (lf 118208171532423) (lf 55531042086981) (lf 1007723) (lf 136349106503696)) (node (lf 417827) (lf 7449747535) (lf 17249018089) (lf 1638435))) (node (node (node (lf 13355835527) (lf 16912449603) (lf 13355835527) (lf 13355835527)) (lf 16040583343) (lf 1117010369560772760) (lf 3244331)) (node (lf 10403111059) (lf 12685107357) (lf 13134550210374361710628) (lf 3375473)) (node (lf 17044376608787) (lf 47834057990151) (lf 1135037413930401964) (lf 125354526933016)) (node (lf 125906229502117) (lf 6510223437) (lf 208915598884972) (lf 16644333688))) (node (node (node (lf 110510650499205) (lf 125358553464916) (lf 110510650499205) (lf 110510650499205)) (lf 3691421747) (lf 8265136760400524181660) (lf 3350935)) (node (lf 99516071190675) (lf 34638307647519) (lf 128108608413863) (lf 3187075)) (node (lf 85835946946058649289785356) (lf 13490495625) (lf 7449944145) (lf 123155772080156)) (node (lf 92919941079177) (lf 14698602707) (lf 14093884496544365527102) (lf 1925288)))) (node (node (node (node (lf 1597575) (lf 1638454) (lf 1597575) (lf 1597575)) (lf 1053944579064430754) (lf 14967038151) (lf 3227907)) (node (node (lf 918828891648401540) (lf 138553498501216) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228309031) (lf 140202833862863) (lf 3539285)) (node (lf 47832447000599) (lf 17181425840) (lf 136904835915945) (lf 11275468816)) (node (lf 53328528793629) (lf 12249124497688531337228) (lf 1859795) (lf 15771877406))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 16711950549) (lf 3522841)) (node (node (lf 792713258540826760) (lf 16913358972) (lf 792713258540826760) (lf 792713258540826760)) (lf 12819325107) (lf 15101321437) (lf 3228003)) (node (lf 963857191810515078) (lf 125907840344261) (lf 2056427) (lf 86871619387416)) (node (lf 1466531) (lf 14027448519) (lf 8389615707) (lf 14362001443))) (node (node (node (lf 7305658333200028598407) (lf 14228717652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719377) (lf 8255168603) (lf 3440943)) (node (lf 1220629) (lf 12685058221) (lf 1062977070778040516) (lf 3482023)) (node (lf 120407194837147) (lf 127007486189767) (lf 7449927727) (lf 136349643374616)) (node (lf 8412526040113556504708) (lf 114912858284177) (lf 208915598770236) (lf 17046986878))) (node (node (node (lf 92919001391241) (lf 136353669906516) (lf 92919001391241) (lf 92919001391241)) (lf 12550824083) (lf 1826911) (lf 3342661)) (node (lf 86321931657349) (lf 12819325087) (lf 135805189808295) (lf 3416479)) (node (lf 103914386186389) (lf 647245) (lf 1657385143260479536) (lf 15771861020)) (node (lf 128104447385737) (lf 186922681647172) (lf 9445881521099733975230) (lf 12080037940)))) (node (node (node (node (lf 2483101701) (lf 15301640246) (lf 2483101701) (lf 2483101701)) (lf 7315267629) (lf 9076798001593970114710) (lf 3416479)) (node (node (lf 9961593105863934074886) (lf 15772450916) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 34638307680279) (lf 140202699612319) (lf 3473751)) (node (lf 47832446984199) (lf 581699) (lf 128108474212521) (lf 13087408144)) (node (lf 18143888220177) (lf 15906480325) (lf 17114800375) (lf 1376291))) (node (node (node (lf 4764803079) (lf 15302418532) (lf 4764803079) (lf 4764803079)) (lf 91277957943850287122137102) (lf 16711852185) (lf 3326241)) (node (node (lf 936845489248256136) (lf 139654620758136) (lf 936845489248256136) (lf 936845489248256136)) (lf 16845856923) (lf 6913040483) (lf 3424613)) (node (lf 2214797335) (lf 117111747289221) (lf 7315693613) (lf 98966247473176)) (node (lf 10773132750418740527108) (lf 14966972615) (lf 17114833147) (lf 15301640227))) (node (node (node (lf 1188959098322862084) (lf 15436677222) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 97318524493969) (lf 14967070875) (lf 3506485)) (node (lf 46731190542357) (lf 16980091053) (lf 1062977070777794724) (lf 3252619)) (node (lf 120409073901723) (lf 127008023109831) (lf 69826438291503) (lf 10940022812)) (node (lf 10847144907794593103878) (lf 1008921229187940496) (lf 1153060609606779068) (lf 1597608))) (node (node (node (lf 7379454313395251101828) (lf 125358687682646) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094074917) (lf 53332690001999) (lf 3162443)) (node (lf 117108257235077) (lf 17114325151) (lf 9076843046387410583718) (lf 3539325)) (node (lf 990895282651824268) (lf 1679555) (lf 1007715) (lf 10603487262)) (node (lf 1044931881915957384) (lf 186922681532436) (lf 141304359002361) (lf 116560312827956))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080472116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532077) (lf 52232641470535) (lf 17249050873)) (node (node (lf 9887797121270329483268) (lf 138552827412566) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 103915996995749) (lf 69825498701855) (lf 3342667)) (node (lf 117110136283269) (lf 17248542909) (lf 66527500755045) (lf 3506559)) (node (lf 87421577519247) (lf 1925327) (lf 1666398938913718322) (lf 10603749406))) (node (node (node (lf 4630814725) (lf 16912449590) (lf 4630814725) (lf 4630814725)) (lf 11879686309) (lf 15101255881) (lf 3383707)) (node (node (lf 96217938911367) (lf 15772467302) (lf 96217938911367) (lf 96217938911367)) (lf 8120623129) (lf 8265145767599913156766) (lf 3375457)) (node (lf 118208171548823) (lf 1728707) (lf 893035) (lf 125353990062096)) (node (lf 1335331) (lf 8707854109071898083468) (lf 16577781975) (lf 1335350))) (node (node (node (lf 13355786375) (lf 1925315) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 1117015867253227720) (lf 3227943)) (node (lf 10403094675) (lf 68723570745373) (lf 59930162520133) (lf 3424615)) (node (lf 10268876937) (lf 8412670172895966150788) (lf 139104127590573) (lf 116558433779736)) (node (lf 125906229469349) (lf 16040714383) (lf 16846119099) (lf 1335403))) (node (node (node (lf 110511187370119) (lf 17047289982) (lf 110511187370119) (lf 110511187370119)) (lf 11879653521) (lf 139103322218701) (lf 3227961)) (node (lf 46732801122309) (lf 1564735) (lf 13208337187768711561254) (lf 3473785)) (node (lf 1286173) (lf 15638012103) (lf 1144045712696787118) (lf 13423050780)) (node (lf 783718705347707014) (lf 6107619411) (lf 1720444884832075838) (lf 15302197348)))) (node (node (node (node (lf 1597573) (lf 139650057355316) (lf 1597573) (lf 1597573)) (lf 1925295) (lf 1540282755446259734) (lf 3162371)) (node (node (lf 112710479126669) (lf 15033262176) (lf 112710479126669) (lf 112710479126669)) (lf 103366241173652) (lf 52232641437727) (lf 3424597)) (node (lf 30238650343447) (lf 140750240579760) (lf 128108608659657) (lf 86871082516496)) (node (lf 999903581552459926) (lf 5436448837) (lf 2056419) (lf 117658348077086))) (node (node (node (lf 11074117765) (lf 14227767363) (lf 11074117765) (lf 11074117765)) (lf 11611185293) (lf 14430052505) (lf 3178773)) (node (node (lf 927837191354310790) (lf 16643981419) (lf 927837191354310790) (lf 927837191354310790)) (lf 8254890043) (lf 193520556818464) (lf 3490145)) (node (lf 963857191877664914) (lf 55531042021381) (lf 1941739) (lf 138548129792016)) (node (lf 811043) (lf 6375989319) (lf 140754200477928) (lf 1638563))) (node (node (node (lf 11208417415) (lf 16913031292) (lf 11208417415) (lf 11208417415)) (lf 16040452239) (lf 1117015867253129368) (lf 3309867)) (node (lf 12013756563) (lf 16980091067) (lf 13134568224772871192612) (lf 3408241)) (node (lf 10404369013426501148690) (lf 56630687883271) (lf 1957999) (lf 126454038577176)) (node (lf 125906229436549) (lf 53331750395921) (lf 1711436586065690684) (lf 16912449571))) (node (node (node (lf 92919001325701) (lf 126458065109076) (lf 92919001325701) (lf 92919001325701)) (lf 3959873587) (lf 9298167940976811344028) (lf 3547567)) (node (lf 99516339626131) (lf 69823216672815) (lf 131407143526599) (lf 3219847)) (node (lf 10478020867438799962132) (lf 15638077641) (lf 7449944113) (lf 125354795368476)) (node (lf 128104984289447) (lf 14430134419) (lf 141304358756543) (lf 16644374648)))) (node (node (node (node (lf 1335443) (lf 14227767350) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 14967038103) (lf 3252619)) (node (node (lf 918828892453707908) (lf 139653010145376) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228309015) (lf 140202833862815) (lf 3359063)) (node (lf 47832446984211) (lf 17181409456) (lf 128108608430249) (lf 98965710602256)) (node (lf 18144022437905) (lf 15906513101) (lf 1859763) (lf 136350046027806))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 15101239449) (lf 3277083)) (node (node (lf 936828446616682632) (lf 17046683755) (lf 936828446616682632) (lf 936828446616682632)) (lf 12819325083) (lf 17248821471) (lf 3309923)) (node (lf 1253401) (lf 125908377215173) (lf 1941613) (lf 10200834072)) (node (lf 1859747) (lf 14966989007) (lf 8389615675) (lf 14362632278))) (node (node (node (lf 1122313) (lf 14362935382) (lf 1122313) (lf 1122313)) (lf 3288702993) (lf 6107586587) (lf 3211569)) (node (lf 46730922074131) (lf 12685058205) (lf 1062977070778040484) (lf 3359091)) (node (lf 102814874558611) (lf 127008023060679) (lf 8523735119) (lf 138548666662936)) (node (lf 1368103) (lf 114912724066449) (lf 141304224653533) (lf 12080971828))) (node (node (node (lf 110511187435657) (lf 138552693194836) (lf 110511187435657) (lf 110511187435657)) (lf 837768498751226002) (lf 53332690034775) (lf 3211591)) (node (lf 99516339658901) (lf 17114325179) (lf 9076870068535266394310) (lf 3441021)) (node (lf 846763051944411276) (lf 647235) (lf 1657385143260282928) (lf 136349911810076)) (node (lf 792726454291169416) (lf 186922681647124) (lf 9445881521099197104318) (lf 12080144436)))) (node (node (node (node (lf 4630585349) (lf 15435874358) (lf 4630585349) (lf 4630585349)) (lf 4094009381) (lf 15101255893) (lf 3449251)) (node (node (lf 87420906365063) (lf 136354743648356) (lf 87420906365063) (lf 87420906365063)) (lf 34638307581975) (lf 140202699579599) (lf 3490135)) (node (lf 84022336846697872777953286) (lf 680003) (lf 136904835670185) (lf 13422952464)) (node (lf 53328528777241) (lf 13758931085) (lf 16712130791) (lf 1376419))) (node (node (node (lf 4764917767) (lf 15435874371) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 16711950537) (lf 3178789)) (node (node (lf 936845489248239752) (lf 139654889193596) (lf 936845489248239752) (lf 936845489248239752)) (lf 9224227824150620029082) (lf 106993846205060452603936802) (lf 3457381)) (node (lf 2214797333) (lf 125908377182341) (lf 8389501005) (lf 10200989720)) (node (lf 10773348923200854310916) (lf 16040714439) (lf 16980599003) (lf 15302156388))) (node (node (node (lf 84122371432583) (lf 1638507) (lf 84122371432583) (lf 84122371432583)) (lf 11879702673) (lf 14698569883) (lf 3522869)) (node (lf 46730922074117) (lf 16980091037) (lf 1892455) (lf 3375481)) (node (lf 981871590655615122) (lf 127008023044231) (lf 140203773452495) (lf 11275567132)) (node (lf 96218610196615) (lf 1728595) (lf 1139548160517701820) (lf 1638568))) (node (node (node (lf 7379454317793297612932) (lf 126458199326806) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4094074901) (lf 69825498701911) (lf 3195211)) (node (lf 117110136316053) (lf 140200551866527) (lf 9076870068535266164902) (lf 3359103)) (node (lf 1302559) (lf 1794253) (lf 1007699) (lf 10940039198)) (node (lf 1044931881915941000) (lf 14832803989) (lf 17249067261) (lf 117659824472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23061a5847d0811 0xa4a461c509103d 0x17a2462c101038a 0x232617888c78b66) (w 0x5da465c3e10815 0xfd2466c22d045e 0x852467c5cd0afe 0x17a217bc2f705f6)) (q (w 0x145c1b948d18afe 0x1aee37a86ba91a7 0xb5c14748d58d9e 0x2366380869691af) (w 0x1bca46dc4871191 0x237e35488dd8dea 0x238e25788e18b9a 0x93c05648e58a86))) (q (q (w 0x16342cb84f891cf 0x23ae2a885e691d3 0x6a476c3e107ed 0x1bfa477c0ed01f6) (w 0x23ce37888f18e02 0x16cc24885d10bd2 0x484092801a91eb 0x23e608d840c91ef)) (q (w 0x237436748fb87c2 0x23f62b985cd0d9f 0x23fe17a82f90429 0x1ff2480c4bd09c5) (w 0x202c3fd89038872 0x241e2228854920b 0x10ec43a4909887a 0x1d1a485c90910c6)))) (q (q (q (w 0x1d54486c7450872 0x110c42c490f9216 0x11044314911888a 0x245648888931227) (w 0x1d543a2843f0e95 0x10ec3fe4917922a 0x1b7a48dc7fb1233 0x177248ec6ff0e02)) (q (w 0x1a2a48fc5bd0bfe 0x161a490c6970e02 0x22fa36bc6270dae 0x247a491c6010c0e) (w 0x1c04353492585b2 0x12c4494c6ff124f 0x9840e081f69257 0x102449083f8925b))) (q (q (w 0x10ec435492f87c2 0x10dc42a493190b2 0x15e2498c9310882 0x10bc43d49338a12) (w 0x110442b493590b2 0x24d649a842b126f 0x22f249cc2fd0be9 0x24ee49188bb0bfe)) (q (w 0x24f636486d50d39 0x1aa449fc6f50d19 0x1d3428c87549283 0x249c34b49438e8a) (w 0x187435484b2924f 0x249c20449458d1a 0x189c37f85ea928f 0x1ac435749498d4e))))) (q (q (q (q (w 0x252e2d985e48d5f 0x17924a6c6e50d1d 0x110444b494f8afe 0x11043c8495190ce) (w 0x16f42ed49538f16 0x71c44e821492ab 0x205a4abc1b10382 0x47a4acc8150876)) (q (w 0x70410a411f8c62 0x1d8407f87688c63 0x25762c6828e92b7 0x202a4afc2610429) (w 0x1db24b0c7fb088a 0x1fea4b1c7670882 0x1b324b2c85501fe 0x3fc43a49678e02))) (q (q (w 0x71c14649699016 0x193c352868492d7 0xa3a327c20106f2 0x25be079896d84e6) (w 0xa4a4b8c0f30035 0xb642ee49738382 0x25de17e831492eb 0x1946100861b0ca1)) (q (w 0x7044bcc2f7061d 0x170410a497b85b2 0x3dc07c87fc92fb 0x15442f540f992b6) (w 0x25fe113821492b7 0x212e3e6884b0035 0x260621784451109 0x2604431843110ad)))) (q (q (q (w 0x1afc36a86909307 0x13344c3c3f9130b 0x262e285874c9313 0x1a4a4c6c94507f9) (w 0x17f42d7498f8d62 0x6c40d981fa9323 0x265637286e29327 0x8524cbc93f0dc1)) (q (w 0x1c0436149998456 0x266e2dc85e88d87 0x179c4b3c9670dfd 0x145c0f181fc933b) (w 0x188631086e6933f 0x7fa4d0c9970b55 0x102a4d1c2610382 0x1a5c37f89a591a2))) (q (q (w 0x1bfe25886a70c4e 0x1dfe3bf87890035 0x1e2609381290246 0x1edc41a88f70f1d) (w 0x11fc37f47898f12 0x23de16f83168dff 0xd761ae835510ad 0x25c24d3c6e50ded)) (q (w 0x14e42ea4971820e 0x26ae05e87229353 0x26b6122823f0619 0x15324d7c60110f1) (w 0x117425249b1873a 0x26ce0c9818b077a 0x1a6a4dac33709b1 0x26e638289b78dca)))))) (q (q (q (q (q (w 0x16f42f849bb8812 0x26fe36e8614937b 0x189c4e0c6a70959 0x1364118854c9387) (w 0x8c40ff49c589aa 0x166a4e3c54d0456 0x10e43a249c98b92 0xb4c17182149397)) (q (w 0x1c4df8680939b 0x1bc42e649bf86f2 0x238425649cf8c4e 0x187437985d091c3) (w 0x274e46f85d093a3 0x18c414849d58966 0x275e36e86808c63 0x10224ecc57d0995))) (q (q (w 0x1ac0ff49db88fe 0x554232846280d7 0x118e138821482ab 0x18624eec9290bd1) (w 0x9cc06946198c36 0x136411589b08c37 0x26c60e384d703fe 0x277e38386af0959)) (q (w 0x13524f0c8db090e 0x17924f1c3f50656 0x1c1425685cd0ad6 0x189c30f86a70de2) (w 0x10244f2c6970d36 0x1d5c4f3c47f0b66 0xf8430086070eb2 0x1a7e358869e93d3)))) (q (q (q (w 0x3bc4b646638cc6 0x27ae462801b0d63 0x1d141ab89e90e91 0x272e1a489cb0e8e) (w 0xfda4f4c5b30b99 0x167c2d749ed81ca 0x272c4f8c4ed13df 0x27ce2d985d09397)) (q (w 0x12ba4fac8df0965 0x25042574947928e 0x27e6151881893ef 0x10224fdc5391039) (w 0x274c25749fd87c2 0x280649384ae93ff 0x852501c2a3102d 0x7843f14a058b8a))) (q (q (w 0x18d63128634940f 0xc5c18a82db11fd 0x23fc16683109413 0x282e5048261042a) (w 0x2052506c3d30961 0xfdc1f0881906ae 0x284606e8760941f 0xff4509c94d0ded)) (q (w 0x136429b832b0b9a 0x15fc1fb4a1589ae 0x1bdc3498a178ba2 0x196c32e861f0c46) (w 0x185c30a80068cb7 0x187c34783f68cbb 0x14e426a887c9433 0x24844ed4a1b8a6e))))) (q (q (q (q (w 0x63a50ec3e107ee 0xb042e84a1f82a6 0x288e29c885a9443 0x1fd2512c3930b99) (w 0xae42cd4a2781c2 0x28ae31286649453 0x2314516c2730035 0x78410a4a2f851e)) (q (w 0x28ce29c87e69463 0x28d640a82a30ff5 0x1732312c6250cbd 0x1a3c4fd861f0dee) (w 0xcbc42d465f941e 0x272c1ab8a34941f 0xb41ce8340946b 0x71c4d884d709b2))) (q (q (w 0x172410681e6946f 0xfbc139837f0b36 0x135c01b801b0682 0x14c0d9832509aa) (w 0x17241bf89c49473 0x172c0d981e7041a 0xfbc139859b0bc6 0x167c26c81cf0036)) (q (w 0x80c2a64a3b8366 0x28dc51d839d03ce 0x14c0d983250a5e 0xd5c1f984f109da) (w 0x28e251dca350b96 0xdc0e383410702 0x28d451d84d509ae 0x13b42cf83250bc6)))) (q (q (q (w 0x172c1ab83f309e2 0xe043008a389477 0x135c01b81c70682 0x1fca51cc32509aa) (w 0x14bc51b8a3d8c02 0x28de2e583251472 0x203c51cc2a31051 0x167c51d8a370c02)) (q (w 0xfcc4e584f109da 0x219a51bc9f106ae 0x19341004a3b8c02 0x28fe50983f68c9b) (w 0x15fc2e64a418b9a 0x1bc4522c3f71487 0x16145204a478d16 0xd5c51d4a498b02))) (q (q (w 0x292e34083789477 0x8524f5c2d713d5 0x268c1868a4d8596 0x504150805705ce) (w 0x185c30a80070226 0xde438f868104ce 0xf2c1e9847907ca 0x1a3c25984af07ee)) (q (w 0x187430f86330d52 0x189c37986f70cc2 0xcb45238a490b9a 0x1eb442d8a23033e) (w 0x283c3b3885f10c2 0x27ac2d981d70636 0x288c2e646158366 0xff4347861f0dee))))))) (q (q (q (q (q (q (w 0x1f7c0f0865f0c2a 0xc9451d85b3146a 0xd5c4e584ed00a6 0x1f7a30aca3713e2) (w 0x6cc192876713d6 0xb4410a461780a6 0x197e51782e185c2 0x3741ab86171469)) (q (w 0x28b230ac9cb0c2a 0x185e149828f038a 0x14d42c982b30c61 0x18c64f5877a8567) (w 0x14c330c1b303cd 0xfd42bf85d08d03 0x1a3e30e868d0de6 0x1ab4507c6d50da5))) (q (q (w 0x28be259857b145b 0x1fa51ac0dd0ecd 0x8b4147407f8056 0x28de30385ae845b) (w 0x9da508c0e11421 0xf4c38f4a3b819e 0x293e2cf8a369493 0x151c26b4a5189da)) (q (w 0x29562c085e894a7 0x1a319c93f0c65 0x209a307c6110c1e 0xd5c43246118546) (w 0xfda30ac61514a2 0x79a346c61d0d1a 0x1de416b89eb135a 0xc324f5c1b3033e)))) (q (q (q (w 0x12ba52bc2530582 0x20344f5892308fe 0x276c49149eb8c22 0x27ac35386270d2e) (w 0x167c1a483250b5e 0xf844e584ed00a6 0x2812491c615110e 0x18cc1fb49eb8a6a)) (q (w 0x28160f5830c8c67 0x197e0d9865f03cd 0xb2c1388a050519 0x1e3c4d1821511fe) (w 0x222446d844906d2 0x79c15187ff0c02 0x14c0d984a91032 0xfcc27687031106))) (q (q (w 0x1854503892313e2 0xd9450d4a059396 0x22242d984490b9a 0x281430e86f30c02) (w 0xfcc27884ed0952 0x185649189f10c2a 0x28744ed813f1401 0x18c230ec3e108fe)) (q (w 0x1a2c40783f701ba 0x103434b87010546 0xc943008829022a 0x14c0d983e10692) (w 0x27c430a861d147a 0x17ca30ac9cb0692 0xf844ed461d8b7a 0x1bce08887848c63))))) (q (q (q (q (w 0x21a230aca510c29 0x6a491c3570872 0x16641398403005a 0x704114829103fe) (w 0x6a502c9710c2e 0xa442cd81c507d6 0x11c4502846312e2 0xdec1c283870cbe)) (q (w 0xacc211843906c2 0x13b42cf81e10c2e 0x6cc029897109e2 0x28cc2e74a05864a) (w 0x1a5c0e786270de2 0x1fcc4ed801b0b66 0x166c2fd83df07d6 0x1722503c349064a))) (q (q (w 0x25c41488a070c02 0xb043f687f1064a 0x236c0c98780940f 0x103c34d861f0e0a) (w 0x17ec09887f308fe 0xd24503859304e6 0xef41e083850fe2 0x1f6408a832506c2)) (q (w 0x1a9c257461f8fc6 0x1c5434b81a30c4e 0xbc23f80b9081e 0x1fc2fd801b0fe6) (w 0xa3c149859304e6 0x8fc3ec81150c3e 0xef4340820d048a 0x1f8c1b083c1076a)))) (q (q (q (w 0x13cc2cf83490846 0x14c4b889cb09e2 0x27c421c83250366 0x1fe52884a9140a) (w 0x1bea1dac33f09b1 0x7843f044f38c46 0x215230fc07f0c2a 0x188e30a807f1246)) (q (w 0x21b434b8539139d 0xda408a89b1081e 0x11fc224881703ce 0x16cc30f8623080a) (w 0x21cc43b89f1135e 0x6cc254834900fe 0x272c27884ed00a6 0x272a03fca510c2a))) (q (q (w 0x185403f87fd1406 0x187e0a881788c2b 0x1fca311c10d0325 0x1fd2313c7e308fe) (w 0x1fc3fd4681822a 0xd5440a407f86aa 0x1fe4e5807f0546 0x1fc192842306c1)) (q (w 0x185421c80530c2a 0x18564e1869680ff 0x2192068c0d107e1 0x1fc528869b888a) (w 0x248e0728a1c91b7 0x1fa4b8c10d0291 0x25144f649af8862 0x3541fb494587c2)))))) (q (q (q (q (q (w 0x272e29c85cc9387 0x28ec2e480d10b35 0xc944d9818d056e 0x3461b083850782) (w 0x6cc21884451106 0x172c2548053064a 0x1e3a2e4c3f304f2 0x11d423f85c90862)) (q (w 0x236c03f84f10b3e 0x273e22283609367 0x1e3c2e48a05877a 0x172602983250862) (w 0x27962d989e50c61 0xd242cf89b30b92 0x172646d807f09e2 0x1e34218844501a1))) (q (q (w 0xc940d9843d10e6 0x34613c84a900a6 0x14c1928431139d 0x13c42cf80d1077a) (w 0x172446d85cb00fe 0x172621e807e81a3 0x166a13bc2771391 0x28a215ec2bd0576)) (q (w 0x9dc15e8191056a 0x279213bc12107e2 0x9dc3c742b588fe 0xd841c283c1056a) (w 0x17244848431088a 0xc941a4859f0366 0x172c03f84f100a6 0x9de068827911b6)))) (q (q (q (w 0x14c192841b1409 0x1e5409389ce856b 0x34415a8277070e 0x34603f8053064a) (w 0x205a13bc44500fd 0xd7215ac81913ca 0x19bc33282a10236 0x9b446482f10e12)) (q (w 0x9dc1b0843d056a 0x14c192834903ae 0x34424388db00fe 0x219a068c07f0862) (w 0x1fc0688277888a 0xad612380ac81a3 0x106e15086630819 0x27f2068c60101a1))) (q (q (w 0x272a2e4c7010d2e 0x279c40746638df6 0x1ffc3fe83e10c02 0x26bc06888db0692) (w 0x27a2068c07f087a 0xcac4e288671446 0x172c378868b07ea 0x79a2e4c3e10b92)) (q (w 0x6cc12283070c2e 0x197a0f3c053064a 0xaf40b182d7135a 0x6440c9812107e2) (w 0x11fc240879b03ce 0x23bc21e83490b92 0xe141bd83870366 0x11141b083c1077a))))) (q (q (q (q (w 0x29320f3c053064a 0x79c1ae42bd85aa 0x344222836109e2 0xc9403f859f09da) (w 0x180446d8053135e 0x1fc222843d10aa 0x3460d089fe80ff 0x15d203fc07f13e1)) (q (w 0x206a0f3c5e512ce 0xe7426b435d8546 0x182c44b43bd89b2 0x27c430089f100fe) (w 0x13c638086b889db 0x106e178811b0835 0x15d22e4c247015d 0x160c2714617933a))) (q (q (w 0x97c15e465f881a 0x1d8a332c3150622 0x374476470181ba 0xc442a382f691b7) (w 0x23be2de82d90bb6 0xc4418b826505ed 0x164c113828c933b 0x2f24d7c22b0bb6)) (q (w 0x15442f249b3814a 0x273e37287049393 0x167c28684c109f9 0x279e4d386bc93cb) (w 0x27c618b82270525 0x2486465892107ed 0x281616c88b50579 0x281e16682db0429)))) (q (q (q (w 0x1742319c6330281 0x28a62d98a1b947e 0x28a2519c93d0819 0x74c1464a2981ba) (w 0xa4a51dc20704e2 0xefc2b34a3d8372 0x28fe2c184e6877f 0x2322368c6e50da1)) (q (w 0x23542ba4a4d8922 0xfec50985d291ab 0x1af637286bc87f7 0x1b1a4c2c9850991) (w 0x1b5436449cf939e 0x284e29c85ce8d93 0xa4a35fc6d50d7d 0x14428046d581ee))) (q (q (w 0x23fc11f831494a3 0x23fa52cc2d5057a 0x296e188831704ca 0x23fc12f80a504a1) (w 0x296c16a82bd14b2 0x17742c9828e94b3 0x269e4d386e294bb 0x16cc52fc5ab0ba2)) (q (w 0x28fe51f840c94c3 0x16aa531c8d90dbd 0x298c205491d923a 0x29961f08a638b56) (w 0x232a533c153057d 0x24744634a699372 0xa4015829294d7 0x16ac4cb83f68053)))))))) (q (q (q (q (q (q (q (w 0x29b62a8886e932f 0x29be43783e110fd 0x13c626684f10d2d 0x25fa34bc0d50525) (w 0x29a4526497f8482 0x13f2534c11b0922 0xb544f84a71808e 0xa4c138897e93e3)) (q (w 0x26ca539c317051e 0x165c1464a758616 0x29e62d184fc94ef 0xa4253dca7709ad) (w 0x90c2f94a7d8b2e 0x23d617888f494ff 0x16aa30cc619000d 0xc424d3c5d5134e))) (q (q (w 0x2f2540c2c105ce 0x73c1484a83813e 0x269e29c89a6950b 0x265a543c4bd09c9) (w 0x18842d54a8987c2 0x8b414846218da6 0x1b4636886e2845b 0x4d2369c6e10b55)) (q (w 0x15d2371c00b0012 0xb0451e4a8b8aa2 0x2a3625e84e6947b 0x29824dcc9b90815) (w 0xf845144a8f8582 0x4cc008812e9523 0x4ce47f8314825f 0x2a4e00880090211)))) (q (q (q (w 0x1b1a54ac9cf0bd5 0x90c4f546c78dca 0xb7416782148dcb 0x24861f08920952f) (w 0x13ce34984f30ba9 0x19ca31dc66f0c75 0x19ce199837913ae 0x209a349c5390a7e)) (q (w 0x176a4ebc7990236 0xa3c53985930a5e 0x17e2539c2d90622 0x17722fbc5f70b12) (w 0x4d22fcc9af12fa 0x8bc0e94a9984e6 0xf1c4734a9b805e 0x172602585c891cf))) (q (q (w 0x2a6a15ac04b0569 0x14c42b24a9b8362 0xd8e19283628acb 0xd82261c3290985) (w 0xc9c1f84361864a 0xd1e191834687e3 0xd0a1a0c3230681 0xc8c1a243438646)) (q (w 0x7a60d981e8868b 0x152a2b3c5310acd 0x14bc2a6454b8a5e 0x152629785488a9b) (w 0x7420e9c1b103a5 0x6c40ea41d18362 0x25fe0d8897e83ab 0x235a1dfc531077d))))) (q (q (q (q (w 0x6ac0ee48d781ee 0xcce18d833283bb 0xd4a1a8c31d06a1 0x6a40de4353863a) (w 0xcc618d8330837b 0x6fa25fc52b097d 0x1a44cf41bf8352 0xb8e17189ae933f)) (q (w 0x28ea4d7c52f138d 0x149c34942118422 0x25ee0d8897a8d27 0x802003c613000d) (w 0x192c10046138c92 0x89632982248403 0xde211ec6550479 0x19fc1bc46498cfa))) (q (q (w 0x194e34183788c97 0xde232ac68506f1 0x1a241ca43798d0e 0x19f635a84be872b) (w 0x161a25fc6b7097d 0x1b6c2c3467f8db2 0x19fe37a867e8b0f 0x184a31cc66f0c71)) (q (w 0x1bb432446138dda 0x190637786408c93 0x802003c6ef000d 0x1bbc32542018dde) (w 0x190e36e86428c97 0x199a323c6dd0c8d 0x1b7433c46678dba 0x19e636e867c8cdf)))) (q (q (q (w 0x1952329c6cb0ca5 0x19b432246558d4a 0x18ae336862a8c8b 0x196231ec66d0c79) (w 0x211c00d46598cda 0xe0e1c1801a8cdb 0x6a193c3270035 0x1ea400d43238646)) (q (w 0x1a0e422801a8cfb 0x6a18cc3190035 0xca400d4325864a 0xdf61be801a8653) (w 0x6a1c4c3890035 0x20f400d46858fba 0x1a26416801a8d0f 0x6a352c8310035))) (q (q (w 0x214c00d46b5909e 0x1b2e41a801a8d6f 0x6a36cc8130035 0x1d0c00d46db9082) (w 0x1bb641c801a8dbb 0x6a377c7f90035 0x641c6401b8e3a 0x3e007838c8033)) (q (w 0x19b200ac0150719 0x6dc261438d8f92 0x19b60d3867c8987 0xc6233ec7c70d05) (w 0x6dc19443198f56 0x12fe0d784be8653 0x1a1233cc1af0cf1 0x1efc34346838f3e)))))) (q (q (q (q (q (w 0x1a1e3d786888d0b 0x1ad2344c7b30d49 0x1f5435b46a58fa2 0x1ade3db86ca8d6b) (w 0x1b6a365c7a70db1 0x1ce436e46d98f86 0x1b763dd86ec8db7 0x6a376c7a30ddd)) (q (w 0xc6c349401b8e26 0x1bbe28d89b08d27 0x136a37ac5ff11dd 0x74a389c5d50a6e) (w 0x1c76148822d0056 0x3c00a80191095 0x23742e647439162 0x14e42d98a4d0e06))) (q (q (w 0x7ec11381d48f53 0x78c28b899f044f 0x71c13982908f7f 0x1f762a888048f93) (w 0x200a3fcc1c50521 0x142c45148138a16 0x20c6285881c905b 0x228241ac50b10b5)) (q (w 0x1b442bd48398a16 0x8a437246d18b56 0xc442fa85f70dcb 0x169425082fd062a) (w 0x210635f84ca907b 0x2116120824b0169 0x9c4019c0330519 0x90410a82118422)))) (q (q (q (w 0x29cc18b831105c6 0xcc63388330908f 0x213e1498a9b02f9 0x132c429c57d0b99) (w 0x26fa477c6bb11ba 0xff21f1c3e507c6 0x3744c649b181ba 0xe84118854a937f)) (q (w 0x176c2ee828d138f 0x25f251dc5890b1a 0x17862f085dd0456 0x211a4bec5bd0be9) (w 0x844147484785b2 0x97c10a421184e2 0x11e44cd4a4d84ca 0xf2c1e68378953b))) (q (q (w 0x2a8623d84ae953f 0x299a551c0350211 0x14a42ba4aa584e2 0xfb40aa4aa78a4e) (w 0x34a0aac5bf0936 0x54413983ef0256 0x2934396412b81de 0x12ba1f6c7cd1162)) (q (w 0x11e4257449b9252 0x20a417e87848b7f 0x23c446883f69553 0x12bc35486a7127e) (w 0x2ab604f81929557 0x9961cf8265012d 0x2a1a1cfc39f012d 0x121c2f54aaf8aa2))))) (q (q (q (q (w 0x41c18c4ab185e2 0xe842ee4ab381e6 0x12f42a884e2956b 0x22403680be956f) (w 0x2ae60318a8280db 0x2aee04f808d0169 0x17a255ec3cd0965 0x132c3de42eb85d6)) (q (w 0x15ca0d4c1a9035e 0xbf44be4abf8766 0x18ec0c04ac18bfe 0x213429c84c89587) (w 0x2b1618d83211076 0x149c29685cf1165 0x2b262d98a12958f 0x184c164c6690591))) (q (q (w 0x14e447742af855e 0x173429682ae8cd3 0x14b42e642af8baa 0xb0c2db85d09597) (w 0x1b455c884a959b 0xc7c18d83f49573 0x2b462ff8954959f 0x2b2a569c52b0995)) (q (w 0x86c2ea4acb8a4e 0xff419683e295ab 0x138a56bcacf07ee 0x1de256cc3af0766) (w 0x132256dc2d905ae 0x14a42f24add897a 0xd5c27b4adf8a5a 0x2b4e2938ad295c3)))) (q (q (q (w 0x2b8e2a2821b0b9d 0x2b8a01bc0370645 0x5434249d993b2 0x2b52571c00f0032) (w 0x1f445024ad5843a 0x6c401b4a0585b2 0x2b962dd85e6806f 0x2ba573c6c90dcd)) (q (w 0x233a057c0b906f6 0x292a05cc38f0722 0x5435b4ae98cde 0x2bae4418019001e) (w 0x2762576c58f0bf5 0x237435d821d0432 0x17344f384c893b3 0x231a577c543071e))) (q (q (w 0x16cc4ff449b8936 0x120c23c8a4a95e3 0x2bd606e8aaa95e7 0xaf257bc5fd12a9) (w 0x296c52c8665049a 0xf3e1e784b294b3 0x2be629a85f11171 0x2bee0da81b10519)) (q (w 0xa4257cc53115f1 0xb5c1494afd8b26 0x1e2c52c871e95ff 0x1c82580c7af10c2) (w 0x1ecc439878d14b2 0x1d7416b8afa9607 0x2c1654f84b28ebb 0x1982583c5b50b99))))))) (q (q (q (q (q (q (w 0x2c2627e84f70492 0xfda261c5330985 0xa3a585c4af1282 0x9342b240338066) (w 0x2c3e55a8af6961b 0x2c4625789290bc9 0x159a589c10f0f1d 0x2b3c41743b98772)) (q (w 0x77632381dc962b 0xd42323cad90961 0x263c1fa40418082 0x2bbc264857f0d82) (w 0x233a56cc38f0a86 0x237449f8543065a 0xeb41d484e2919f 0x1752323c647075b))) (q (q (w 0x37c1fe4aef8a6e 0x15c425643fd865e 0x2c5e37b86ab0baa 0x16aa52fc57f14bd) (w 0x12bc58cc6ab132a 0x13dc27684f89637 0xc4a276c59d0bc6 0xdfc23743138486)) (q (w 0x12043c0446f88e6 0x2c760cf88e288e7 0x2c7e205857f1391 0x79a590c67f0e05) (w 0x284a0f3c5510b66 0x185a591c70311ba 0x1f6230bc5390b66 0xbda592c7d7054a)))) (q (q (q (w 0x15d24f8c60313e2 0x166a593c54f0a06 0x160c1fd43f187e2 0x15fc4c343fb8afa) (w 0xfee1fd85d30992 0x1b4a429c8530991 0x11043ef46d38d76 0x29c60228a70930f)) (q (w 0x12bc35388d90815 0x2cae1ce854a9653 0x1c0a596c50b0fcd 0x274646385b313a2) (w 0x1f8a597c57f13fd 0x17fc30e447388e6 0x102c14b85e89663 0xfda599c8d911e2))) (q (q (w 0x1bc434585d104fe 0x2cd61f085b31666 0x12ca59bc62b010d 0x12ca516c579145a) (w 0x12044654b3987a6 0x2cf63c087e31677 0x2bba59fc11b1195 0x165c14984d70582)) (q (w 0x2cf2577ca85039e 0x2cf608681250252 0x11ca577c0fb15dd 0x25b2239c1210246) (w 0x2c64259496d81da 0x2d0e4f385d49683 0x27fc5a2c57f1651 0x1f9c59689a693ff))))) (q (q (q (q (w 0x269e22287ef0fe2 0xe426d83a50a99 0x269c0e7833914fa 0xb6416a82c100e2) (w 0x16ac33486e0934f 0x1f9c3f8850b168f 0xc440dc81cf0bfe 0x1e0417e89a70526)) (q (w 0x261c3f286270902 0x11143f7842f0fc6 0x1f9c2858a64934f 0x2d2e53e84d89693) (w 0x29942818b49039e 0x1a6449f83f50656 0x4344d383e10816 0x1fbc21d87e10292))) (q (q (w 0x1c421787e3088a 0x2d261e48372934f 0xfd425685030656 0x120449f86a714ca) (w 0x2cf43c0869911b2 0x524086812500a2 0x2c5a59ec3e100ce 0xf842058a65136e)) (q (w 0x2c5e16c87f10582 0x19c630786710665 0xfdc2ea80e30726 0x1aa449f88dd0d1e) (w 0x1dc38a81a1095e 0x2c5c086811d0292 0xb041f087db0f3a 0x175258bc2d90fe2)))) (q (q (q (w 0x2d361e989f593ea 0x640d083a70a6e 0x2ac0ad87150126 0x63c1b6837100ee) (w 0xbdc3c081490326 0x11d4313848108e6 0x1d7c3f8846f162e 0x8b416082d9057a)) (q (w 0x1fb4262828f11ae 0x1a0c13980c10f3e 0x1fbc21787e3167a 0x1f9421d87e1088a) (w 0xa4411681d28157 0x1a0c13987d90156 0x1fbc21787e3167a 0x1f9421d87e1088a))) (q (q (w 0x2da055c9a7130e 0xdcc04f80bd04ca 0x6541e487150f02 0x12bc25683490342) (w 0x2ce205bc75f0812 0x27c38a80c18342 0x12043c082fd0326 0x1aa405b84750c4e)) (q (w 0x140c345893f11b2 0x1d7c3418a8907ee 0x51c07d80f701da 0x1f9405580d50286) (w 0x10ec3f083e1130e 0x11143f7842f0fc6 0x2ae22287ef164a 0x2f205bc4150325)))))) (q (q (q (q (q (w 0x24820a3c0a50792 0x66c3c0422d8236 0xc444ce82fd0e2a 0x1f7a132c79f0fda) (w 0x1fc27c40ab8156 0xd24318407f89ee 0x143426084d486e3 0x261e21687de88e7)) (q (w 0x90c1158a4d04d1 0x1e7c3f68b31061e 0xbdc2a3884684d3 0x1e7c3f6827104d2) (w 0xa9c3ec426985b2 0x1f5c15187d8908f 0x1bdc0708a18934f 0xb0416b85d50fae))) (q (q (w 0x1aa409d868c9433 0x286413284af1652 0x10b43f087e307c2 0x1804055873b0872) (w 0x18042d7413b8a72 0x4ec3ef468d8b3a 0x211e42387ee8277 0x4ee055873b0276)) (q (w 0x1f8c1fb84230fc1 0x1fbc0c0840b02d2 0x1f643c082a7021e 0x2ac39d82e705fa) (w 0x6062858b1882d3 0x16742d78b270be5 0xc3c12981810fde 0x17542d8857f02d2)))) (q (q (q (w 0x1acc31d85390b9a 0x236435488dd127e 0x12bc3568a0f0d4e 0x1cec09d875f033e) (w 0x6043f741698156 0xb044d44a198c02 0x286435488dd02d2 0x4ec3af819f095e)) (q (w 0x1f7a09dc0ab0e76 0x5a630085af0a32 0x4ee2ce813b0fce 0x26a61668a4d1411) (w 0x9943c087150ebe 0x1fb40cc81a3033e 0x996055873b0f3e 0x2ac39d813b108d))) (q (q (w 0xb7c234891e8277 0x1cec16c89a68ebf 0x94c2ba4a198156 0x17fc598830f0a9e) (w 0x1f5c134828c962f 0xbdc3ec82310546 0x1cec3cf87ed162e 0x14dc28185ff0156)) (q (w 0x2bdc25786ad141e 0x9942ce85af1432 0x211c09d87f10bfe 0x12ba09dc0ab0e76) (w 0x211c39d426593ba 0x130403f42698156 0x1fa44eec59f0a1a 0x14e42a787e70aa2))))) (q (q (q (q (w 0x1fcc2d988e31622 0x102a50cc2690276 0x16843f187d9022a 0x139414a87d895ef) (w 0x15fc57b85af0a06 0x15442f585e50afa 0xa5630380ab0e76 0x2bde2cf850d0b5d)) (q (w 0xa5630382950fd2 0x1f643f48115163d 0x1cec2d0859f0fc6 0x2c5e47888d90156) (w 0x1cec58f81150fb1 0x2c6609d87f30156 0x2c643f1842d0a45 0x1fcc134829509be))) (q (q (w 0x144c3ef42958276 0x16bc14a87e91633 0x28643f88607162e 0x1a9c46c86c311e2) (w 0x9a409d87f3095e 0xa562ab85e48277 0x1f84490842d0fc5 0x259c2b94a198872)) (q (w 0x1f7a4b3c5511392 0x4ec09e813f1432 0x4ee13480ab0e76 0x296a134c9870fc5) (w 0x90c50349a99352 0x282417e83110bee 0x4ec4c386269433 0x261e063818e8c4f)))) (q (q (q (w 0x5a252dca4d0619 0x14e447e41698b3a 0x16c42a787f107a6 0x17d42fb897d0e2a) (w 0x12043c082fd14b2 0x1f9c3ef842d0fc6 0x11d43cf87ed02d2 0x18042d785030276)) (q (w 0x17d20b4c6270b3a 0x5a44d346278c02 0x1cec42380ab0e76 0x1b0c32f41698156) (w 0x10fc3ef465f91b2 0x1cec42381690fca 0x273c2f341698156 0x1e064c283f88e2b))) (q (q (w 0x1f9e25e85050995 0x211e23b83e71651 0x20ea4d3c1150819 0x1b4c5624b178a16) (w 0x2042562c83b0a16 0x67c2594b1f854e 0x2c9e15187f6964b 0xda59ec42d1055)) (q (w 0xde149828f04e6 0x100a593c2d9164d 0x2d3e08282d7006e 0x2c525a8c0c70631) (w 0x269c34c893f0872 0x20cc18f831d1056 0x1d04222882a96a7 0x204459e8b5316ab))))))))) (q (q (q (q (q (q (q (q (w 0xc7c18e89a696a7 0x1a6449f8ace96af 0x3f607e8b5096b3 0x152a5a8c19b1419) (w 0x9cc1188319039e 0xc625adc28f0526 0x2d6c0768b5d81f6 0xa943fb82d90bbe)) (q (w 0x213422d846106fe 0x2d7e15287f696b7 0x2d865ad85cb1589 0x2bbc18c80c70f91) (w 0x1b8437d85ab0a06 0x2b3c49f898f0156 0x12040ca8b2895df 0x1e1c5b2c11b16c7))) (q (q (w 0xcfc419831902b6 0x2d3c20184250eca 0x2d84577882f01fa 0x117c22d8b5b063e) (w 0x20aa07ec2a50fee 0x3f441b845f8882 0x3f64088b531092 0x20445a982a71091)) (q (w 0x3f45a7c74115df 0xc7c18e88f881fb 0x157c1aa84f691f3 0x71c14943558b46) (w 0x46c56186a096b7 0x2b82561c8f90902 0xc742064ae18b4e 0x7ac27c4b61863e)))) (q (q (q (w 0x23e65ac88f896cf 0x2da615882d702c5 0x20ca5b5c43b1055 0x10dc212883716ca) (w 0x24fc58a4b6d863e 0x2d7258acb6b0dc2 0x1ec4154b5d818e 0x2da45b7c0cd0292)) (q (w 0x7145b7831896e3 0x2d765ae8b710526 0xa4c13981c50631 0x2d743fb4b6f851e) (w 0x3f440880ab054a 0x16f416e85da8157 0x190c0df4b5d8a8e 0x2dce19b84dc96e3))) (q (q (w 0x2ac5bac2a70e81 0x16c436b40ab9022 0x1f6a5bbc321063e 0xadc12081651416) (w 0x210c3d583170622 0xfe2505c2df0c0e 0xc7c0708b770d16 0x282a1fcc26d0636)) (q (w 0x282e055884901fa 0xac45bbc2b70621 0x3f43038a0b02c6 0xc42505c0ab1092) (w 0x181c5bb4b798c0e 0xc5c120899896ef 0x2ddc42187ab0622 0x20aa120c6070bb6))))) (q (q (q (q (w 0x1fdc491882f0872 0x20ba4ccc31d051e 0x110c3a0843507f2 0x16f44288999106e) (w 0x1d024ccc28f0fee 0x108c218882f07f2 0x1fdc3b289991066 0xfe606380cf051e)) (q (w 0x266621882a30e81 0x1244208867f0d31 0x1e1c4cc88330236 0x1fdc13683f902a2) (w 0x16c42de8851051e 0xc8418f831d0482 0x1f2120c0cf018e 0x5242228a4d04b6))) (q (q (w 0x2a5c0b088ff062a 0x1eac30382df05ba 0x52203ec2b11086 0x2c03e42b180ea) (w 0x1f612080cd018e 0x90403e8b270e81 0x212407e88111416 0x14e4267407d8156)) (q (w 0x1f24148883b0372 0x1aec5b78b69019e 0x108c41989a70d32 0xa8c3ed87f71566) (w 0xc8418d831f063a 0x10f43a040cf909a 0x2ac424807d019e 0x212203ec81101fa)))) (q (q (q (w 0x33e41980ab167a 0x1a2c46c8b5716a9 0x1f441780cf159e 0x1f605588491022) (w 0x2ae4178b59134d 0x1072067c59d0b5d 0x2c342fa40fd825a 0xfe62ce82418be2)) (q (w 0x7f2208c33709a9 0x24bc41744cf80ca 0x52421d80d50be3 0x24be18d831d024a) (w 0x154420d81dd0c59 0x15640cd8581013a 0x2ac456185e9030a 0x24bc3c3811b05e2))) (q (q (w 0xa9c09d874100d2 0x18ec23f800506ee 0x276c34f87070d42 0xa32002c31f063a) (w 0x8fc18582150576 0x14740fd81ff1346 0xa943ed87f7038e 0xa9c562874100ce)) (q (w 0x1eac00288510bfe 0x1f4415814b1086 0x164088b531092 0x20aa04ec1a31419) (w 0x23fc186413b885e 0x61609d88328297 0x1d92002c005169e 0x3dc1e9898d0342)))))) (q (q (q (q (q (w 0x4940a4871b01aa 0x23e43fb878714b2 0x1eac2238067054a 0x20cc254831b1086) (w 0x522033c84907e6 0x1fdc03281dd81fe 0xaee09282a50fb6 0x4ec0338b6b105d)) (q (w 0x144088b5300fa 0x20445a9884916ea 0x19e22f8740800b 0xd6c26081e314f1) (w 0x4ee136867e80fb 0xdde06a80ff0be1 0x1441b845f16e9 0x164088b531092))) (q (q (w 0x19a20dc2d716b5 0xfbc0694067963e 0x34e09180ed04e6 0x16aa22fc1b903f5) (w 0x91418a45f18a0e 0x2982316c1f9048b 0x8d42a6471b8a06 0x23e626084d8846b)) (q (w 0x24be2d3835709fd 0x2aa4c6c2330a99 0x10a4419831d063e 0x10d422187411022) (w 0x1e1a033c0671092 0xb645b782bb16da 0xa943ed87f701fe 0x1d044088b531092)))) (q (q (q (w 0x2ae234876515de 0xaee09481230631 0xc624ccc3eb0c35 0x1fda505c06500de) (w 0x212440882a503ba 0x434577874116a6 0x29e44cc8a0a94f3 0x3fc3ed8005021a)) (q (w 0x212440882a50fee 0x2666577874116a6 0x65453cc481095d 0x1d9446c87870d4e) (w 0x186c46b8b610242 0x34c1f582731066 0x3fc0338837000a 0x13c2002caef0e82))) (q (q (w 0x20cc0fe8b610a06 0xc6441d825b03be 0x7140e382bd0576 0x1eac148828f0372) (w 0x282c190831b1086 0x7fa15dcaef0e82 0xbdc12d830d050e 0x214428189a3042a)) (q (w 0x19fc36f85b30b56 0x1eac5b0869911b2 0x2124190831f1086 0x13c6138826b16a6) (w 0xaec27884251065 0x282c07f80ab109a 0xa943fb8999000a 0x20445a988490fb6))))) (q (q (q (q (w 0x282c0a48aef0e82 0x1fdc07f8999000a 0x2d4c42482a50fb6 0x1657787411022) (w 0x1ec4d182f70621 0x210c3d585ff1056 0x16ac2818aef0e82 0xa943fb82d90fb6)) (q (w 0xc7c1fa893f0dc2 0x2044002882f0636 0x612055cb531092 0x1a2c46c831d13b6) (w 0x20bc18d831f07ea 0x1d040338837000a 0x2ae055885115de 0xb5c07b8b5b1589))) (q (q (w 0x1f6c3fb80ab08de 0x21240338005054a 0x2bbc3a0881116a6 0x2ae07b8178800b) (w 0x20fc15dc1e303f5 0xc645628509038e 0x212407680fb1416 0x2bbc3a0850316a6)) (q (w 0xc645ad8b168633 0x282a278cb531092 0x2c5c0e381ff0f92 0x13c415e825b0632) (w 0x2d4c42488430f56 0x1f6c57787410a06 0x13c64d083f48633 0x16ac5778b150e81)))) (q (q (q (w 0x2d7c18c8b531092 0xc664088b531092 0x1d0418d831d06ed 0x2494428847f15de) (w 0x204415287f70632 0x20dc0028b531092 0x142c2d5437780ce 0xddc5ad883b0ecb)) (q (w 0x21444ed88d90dbe 0x1f6c3fb892505b2 0x204418f831d054a 0x19c41b8319000a) (w 0x1d040c28b531092 0x3b43e4400595de 0x61607f829080cf 0xafa0acc159057d))) (q (q (w 0x100426c415782ae 0x3c00c86888633 0x2a921bbc873002a 0x3ec344440185fe) (w 0x90c2b3474181da 0x71c138828c8f0f 0x1f6e12d895e8f57 0x1fde4f6819513ed)) (q (w 0xd82408c5a309ed 0x20be27c84fb0b4e 0x20de17482ef0c9d 0x132241dc5b311c5) (w 0x2c4241fc5390da6 0x39c30c484d8b66 0x6436d485181b6 0x257e3a9800f002a))))))) (q (q (q (q (q (q (w 0x186e1f580f30c35 0x6360c682b702c5 0xade2d982c50ba1 0x26660a48077088d) (w 0x93e12783c70ac9 0x1eb24edc69f1195 0x276c2c34a0b888a 0x6bc0d683e108fe)) (q (w 0x276e28f879c8b0f 0x12ba273ca3309cd 0x3544764a33890e 0x2ace2a884e4954b) (w 0x6a23fcc1070ff1 0x2992369c5390da6 0x2b9c2724ac38902 0x3b407d866c95cf))) (q (q (w 0x154457385aa8cdb 0x17ec23a8a6295cf 0x253e4a7840a94c7 0x119e233854b0bb5) (w 0x1f6c2fc82b90f56 0xc5c18882e304b6 0x1f140d3879d05b2 0x273433680368573)) (q (w 0x7ec26c81e103c6 0xae22fcc4c1006f 0x7840fc42b98c12 0x71c3d582150fb6) (w 0x151c284879d0f82 0x140c16c87c5034e 0x1a743648ab295df 0x1f041f0847f0816)))) (q (q (q (w 0x167c3d881150fa6 0x16bc21c87b50b3a 0x6ac3d6851f085a 0xae43dc87a5035e) (w 0xb8c0e3854a9567 0xc3c2ed828d0742 0xa8417382d912ea 0x1ec446586a11456)) (q (w 0x11fc08a87ad0872 0x16742d087d30f6a 0x140c2d785890b1a 0x1e940d681ab1566) (w 0x1cda0d6c2b90f72 0x23fa0d6c1ad1416 0x69c18b831105c6 0x1e724bac2d90f8a))) (q (q (w 0xa9c39b41ad835a 0x1ec0e385f89567 0x1eb43ce87c10f7a 0x69c28185090a16) (w 0x17e60d687cb0f8a 0x69c03d81c7006d 0x6a4260850f0f8a 0x15442b587c10f5a)) (q (w 0x1e742438ab1095a 0x1b8435d89750efa 0x1ba435786df11e2 0x17e415c87b90b56) (w 0x1f2c3d282a70e6e 0x1f6c4bc4037835a 0x14dc0d487ab16ba 0x1aec01b87d312aa))))) (q (q (q (q (w 0xb642fc85ab0dc2 0x1f2c15387370f3a 0x1e943e281a7035a 0x71c28e8a7a806f) (w 0xa3c0e08462835b 0x118e3e281a70526 0x13be2cd84ef0839 0x1f2a2fcc5ff006d)) (q (w 0x6bc0d5860715ce 0x6be30380368357 0x7840f1866d08c5 0xd7c31887b488c7) (w 0xd2407f866d0f62 0x1ee447484ff051e 0x11fc256466d8572 0x25e628b87ac92eb))) (q (q (w 0x13ec3da83710f61 0xa3c2c585a701fe 0x118c4bc88e90cda 0x1e9415387370f3a) (w 0x28321b8c2b90f72 0x153c1b8466d8342 0x16ac16c86df11b2 0x6ac3e081af0f96)) (q (w 0xdc601b85f90fa6 0x99c2bc83d30e21 0x7e2388c79d04a6 0x1e7423189790382) (w 0x69c47f82a70e6e 0x2ac43be82d90f8a 0xdc438886df11e2 0x1f2c2d586e7141e)))) (q (q (q (w 0x1f4c0d587c1035e 0xae43dc80370bf2 0xdc4388830d0f4a 0x16ac3738a0f05b2) (w 0xae43dc81af0f96 0x6be07d82928357 0x1eb43de8aef0359 0x181c3e5850b0f3a)) (q (w 0xde0d5803705b2 0xd020d5ca9509c9 0x164420e42b9873a 0x10b43d643718bf6) (w 0x164606a8a1488c7 0x1eb22fcc43f0f59 0x11fc4e4471193b6 0x10e43d6477d8b66))) (q (q (w 0x11fc2f247b18f62 0x161c3d849798b66 0x282c39b81150b66 0x1ed401b87cf0f4a) (w 0x118e2fc87b908c6 0x1c44231868d0fa5 0x13641ce89ae88c7 0x14e40d4458789ae)) (q (w 0x1ef428586d28353 0x118c3e580370f9e 0x13040e385868bf3 0x1eb428b807b0bf2) (w 0x1e9415387370f3a 0x161e23187cb006e 0x2aca2fcc2cb0f55 0x1e9428e81ff00f6)))))) (q (q (q (q (q (w 0x69c2fc87db038e 0x1eb423187cb0f8a 0x17c43de41a78f3a 0x1f2c2c387c1034e) (w 0x1aec0d445f188c6 0x17c401b87cf0dc2 0x1f040d387bd0a0e 0xde23187cb0b0e)) (q (w 0x5220d3c2a50f49 0x69c3d041a980ca 0x153c2b941a7806e 0x161e0cc8a7888c7) (w 0x1e820d3c1a70f95 0x111a01bc0370546 0x69a2f8c14900f6 0x1e9401b87371416))) (q (q (w 0x69e12e89b2806f 0x12fa369c22b0a95 0xc8433c44bf8642 0x8d61d282348643) (w 0x1d021d2c5ff16b9 0x141c546467981fe 0x1cde2838a868e23 0x189a03fc59f00fd)) (q (w 0xb5c05546278b3a 0x1d062828ab68157 0x25ea3cec5bd161d 0x243df47a18bfe) (w 0x1eb623f8b348f4b 0x20fa316c25b0c59 0xb5c18b47b18a16 0x1ee60cf89be8f6b)))) (q (q (q (w 0x2bd2277c5a709dd 0xdec1ed47bd833e 0x162c27f43db87ba 0x17f43ce43dd89f6) (w 0x13fe03487a489f7 0x17f63f780790e59 0x1ca639385070e51 0x1e763f780691095)) (q (w 0xc9a338c0370ce1 0x1664015871d00ca 0x2274571471d8362 0x192c35184928f4b) (w 0x132629d84c88927 0xfd2351c67107e9 0x1efe46e893f144a 0xdc307862f01d1))) (q (q (w 0x18be21d885881d3 0x11fc0d081811419 0x1dd445888830e56 0x99c3ed88b9113a) (w 0x1f0616b83150be6 0x3a3e2c1a11681 0x17ec251849d10c2 0xb6400687c10c1a)) (q (w 0x1c6c45c47cb8dc6 0x23fc0ff88b51162 0x1c6e16082fd060a 0x1f6c3e7c24903ed) (w 0x1f2a3e9c531057a 0x164c2c68039067a 0x1b8c38d82710fa6 0xa4c16a82d90ff2))))) (q (q (q (q (w 0x64219ec00d038a 0x116422d82bd048e 0x100c1d184710716 0xc2c0fb833d0062) (w 0x16642c9858d0f82 0x1b8c38d82710fa6 0xb5416c82d70ff2 0x91e00681c50526)) (q (w 0x136c01cc2350071 0x91c0a44235867e 0x109421e82350c5e 0xa4c53e82d90876) (w 0x8d607f806f038a 0xc8c123c4710805 0x7ea19ec37d0712 0x13c02885010a42))) (q (q (w 0x166413987d3067a 0xa4453e858d036a 0xcfe16b82cb05b2 0x222238dc3430805) (w 0x1e6a3e0c4870902 0x1f063e0878f08fe 0x1f2e4328a6b10cd 0x22f441287a91109)) (q (w 0x1f2c3cb88bb113e 0x183418a82e70f82 0x183418a47a98b46 0x1404159824d0ac2) (w 0x7cc29087a90b36 0xa1c0d882d90a06 0xace43087da850f 0x22123d4c1b10596)))) (q (q (q (w 0x22ec45e882511ea 0xbdc3e087cb0f2e 0xaf4275825105ce 0x140c14385330986) (w 0x12402887a9099e 0xb042128125009e 0xcfc0d882d905aa 0x8d421d843d028a)) (q (w 0x120442b428781fe 0x102a275c1951636 0x1f2e26587a98b06 0x1b8436f86bb11b2) (w 0x1dac24085390b56 0x1e4a275c4eb0ede 0x219441a84eb168e 0xcf409084eb9216))) (q (q (w 0xb6421283f3050e 0x6e40d8810d05ae 0x10ec21e8145067e 0x13aa143c0ff046a) (w 0xa1c1f58327024a 0xfcc19f81b10372 0x109421d823501fe 0x43416b82d9087a)) (q (w 0xacc0fb4287828a 0x6d42cc833d009e 0xa1c03381c70522 0x10ec11a80ff028a) (w 0xa1e16b82cb05b2 0x1664159c1a90679 0x19c0e38291036a 0xb5c16c823501fe)))))))) (q (q (q (q (q (q (q (w 0x9cc1594327850e 0x3fc14881b50b32 0xace16b82d9046a 0x100c1f5871d0291) (w 0xe041c5834308e2 0xb5c16c843b01fe 0xdfc22d871a867f 0x11c61f5861b02c2)) (q (w 0xcf2275c28703b9 0xcf60d880ff0e3a 0xf72123c343048d 0x2d3438f43438ac2) (w 0x1d9a38dc8651446 0x2d1c397471d85ae 0x1c740d087270e52 0x684396471d85b2))) (q (q (w 0xd0c38d871d0eee 0xb5c16c82c10c1a 0xc54123837b06c2 0x186c238815b11fe) (w 0x1d4032833d07d6 0x1f6c27581f503da 0x6c40dc833f057a 0xb5c14383270566)) (q (w 0x3fc16a82d90596 0x10f4212843b046a 0x10ec267868682b7 0x96c07f828f04e6) (w 0x91e08d8b2883db 0xc3409a824d14a1 0x7d4290814b0292 0x83c12d89ad03da)))) (q (q (q (w 0x10f4212843b046a 0x165c2c68afb16b6 0xa4c0e0828f04e6 0x8520f6c0ff02b6) (w 0x2bec21d81ed10c2 0xa4c0e0828f04e2 0x26920adc0ff02b6 0x7b608d849105e2)) (q (w 0x18ba0fac1df03ed 0x48436e415b82b6 0x1f9a126c125046b 0x6843ad42879686) (w 0x66c38642b38e1e 0x6a159c2b3032a 0x1cac00a800f0032 0xcf649388ca864f))) (q (q (w 0x474074433f895a 0xa521a1c115022e 0x24ac4e442958afe 0xe4c29e864e87d7) (w 0x11c601b84cd0996 0x13362dc84890bc9 0x193a275c67b06a5 0x186e01b8489091a)) (q (w 0x1a307c0370c1d 0xdc1f14007806e 0x186601b861887c7 0x1942317c0370cb9) (w 0xdc3264651806e 0x184e01b86128c9b 0x2b5a100c0370401 0xdc157465d806e))))) (q (q (q (q (w 0x193e01b864e855f 0x214233dc037106d 0x3ac4254037806e 0x7dc0eb8aae8e37) (w 0x140c28b807b1152 0x154428281aa8e3b 0x167441441ab897a 0x11fc55547298b5e)) (q (w 0x1d6e23b8b0a8e57 0x1f4e2ce859f1159 0x6400780150db9 0x9ec07447f99122) (w 0x131c061803f0cfe 0x1024465802502d6 0xfdc1fa85d10b9a 0x1c1449f88dd136e))) (q (q (w 0x16cc42689790e06 0x9ee23f83e1000a 0x1b6a263c61906f1 0x20de146802904e6) (w 0x20fe22c83c312bd 0x25f42af845912bd 0xe842ff85a31662 0x214616c8ad1124a)) (q (w 0x17fc598883f12f9 0xb6456889250742 0xb641898564907f 0x8542fc873a8627) (w 0x1ce43a9822b0a96 0x17fc1898563061e 0x249416c8ad10742 0x65458d431390a2)))) (q (q (q (w 0x29943a3875f0e66 0x128c3a587350236 0x11d422c895f092a 0x1d2428483130bee) (w 0x16742d287550e7e 0x17fc428883f0e9e 0xb6456889250742 0x8ac2ff83168627)) (q (w 0x1d4c39c831305ee 0x1d32189c2d915a2 0x165c29b853909b6 0x7f401581f8892b) (w 0x163428b84f88057 0x6cc51845658b2e 0x15ca41fc3dd0ebf 0x23c42ab85e50756))) (q (q (w 0x21463738a0f0dbe 0x13f2003c007023d 0x47e2d381e306be 0x292a074c0c301d1) (w 0x1fb2493c47d08ee 0xc242d7892b8a2a 0xa8c411497b8b3e 0x208a4d9c95f134b)) (q (w 0x276e45889bf854a 0x19842804a0b92f6 0x7ac1b283dc941b 0x14bc29884d709aa) (w 0x227443087ed0a66 0x257a512c5030a16 0xe0421b8a31854e 0x1fb2528c38b070e)))))) (q (q (q (q (q (w 0x56c3a94a7982b6 0x208c52882a70fda 0x282c404897b1162 0x14c40f98b6694a3) (w 0x14c27b4a7b8a66 0x2a36299853109f2 0xfc20f7c1ef0fd9 0x2a340f7850106be)) (q (w 0xe2c29885350022 0x32c1c643f18a66 0x14d4019828f0b36 0xc1452883f10a66) (w 0xd4a065ca0b1012 0x2a221a9ca4b0cde 0xa3c44180d5144a 0x22c418280cb0b4e))) (q (q (w 0x21cc505880912f6 0x35454440cb94a2 0x82453d81d287e3 0x8241f882928413) (w 0x1efc5258321098a 0x14941f084890cfe 0x1b8400484df1086 0x1b7c47885e70766)) (q (w 0x140c53585b30b56 0xd7c07e4209951a 0x11d41048aeb0643 0x83c2f18a6b0606) (w 0xe2c1c383810426 0x826546850305ce 0xd7c28081e30fd9 0x29921d9c5330a62)))) (q (q (q (w 0xecc44185258236 0x2be417e84750f2a 0x25ec45882091172 0x16641358a5110e6) (w 0x22d450588091046 0xc2429a83050bb6 0x163454685030a5e 0x106450642098196)) (q (w 0x3ec149814914f6 0xa4299820f0a62 0xe2c1c383811462 0xe3418288230b1a) (w 0x202406582730412 0xece4bd88b11416 0x140420cc36706c1 0xa4c53d866109f2))) (q (q (w 0xecc153875301f6 0x9cc4118209071a 0x282c40480cb0b1a 0x83c298897b1162) (w 0x32e1828533070e 0x82629785350bb5 0x1fb21c6c42f10c1 0x2a2445843b392ae)) (q (w 0x21cc4418861088a 0x83c28383b29087 0x1114430497b8426 0x210c4bd88b11417) (w 0xa3c14680d501fe 0x135c44e48438b1a 0x16bc458850712f6 0x25ee299852f0a06))))) (q (q (q (q (w 0x35407f8a8910e5 0x11d459f8794941b 0x12f41d94a2585fa 0x84c10785b30dae) (w 0x22e45128af88767 0x16ac36f88d90766 0xa3c135829307c2 0x210c4bd8a0d1046)) (q (w 0xe3444180cb114e 0xc141848209116a 0x21cc21b8a788767 0xece50588b10766) (w 0x22c2421c9bf1011 0x282c4ed497b854a 0x23aa1d9c3b31012 0xa9c41148eb8b66))) (q (q (w 0xecc512c95f137f 0x28c61c083870716 0x1042528c2a91011 0x185a208c5330a5e) (w 0xa8c40446178aa2 0x28c434688b094f3 0x2a5628f886094f7 0x29ec51888b10fda)) (q (w 0xb9c12986171172 0x82445a80cb114e 0x229c2828309060a 0x255c53c40cb8196) (w 0x83c28d84d71046 0x257c299852f0426 0xe041c3838b0766 0x28c445880cb113a)))) (q (q (q (w 0x1f143ba40cb8fda 0xe2c1c083870ff2 0x22e425a85f6860b 0xb0429885d10b66) (w 0xc421d9c8b50622 0x25e438188dd1442 0x193a25ac8830b66 0x16742f947758a82)) (q (w 0xd245a44a218c02 0x29e630382089463 0x83c45a8a050411 0x2abe21c886094f7) (w 0x276a368c3d30da1 0x14d429880cb1442 0x180c36887f89567 0xe1c133832704a6))) (q (q (w 0x22c428483810716 0x14d429880cb1442 0xc12368c7ed0a72 0xe1c1c087f907a6) (w 0x299449843058716 0x12a424b87950236 0x235c4418823060a 0x17dc2c685a508ea)) (q (w 0x99c19386d10be6 0x1fb41c0838b070e 0x32c51088b10a12 0x2acc40485350a62) (w 0x28142ff8208860b 0x2892104c20f116a 0x2acc4048209060a 0x22c41c583870702))))))) (q (q (q (q (q (q (w 0x14d429880cb1442 0x135c28e8860860b 0x1b46299852f038e 0x208c36882a51011) (w 0x14c451088b1113a 0xc1406587ed0a6a 0xf4c3108932860b 0x210a310c6090ff2)) (q (w 0x83c29a85db140a 0x142431088b50a5e 0xe1c133832704a6 0x22e42a883810716) (w 0x188645a87ed060a 0xe2c1c0844308d9 0xb7c29a852f0bb2 0x1884458860714f2))) (q (q (w 0x1884458843d116a 0x181c53d88091366 0xe1c45a86211162 0x272a2ecc3810716) (w 0x12d43fc46218b66 0xe04430843f085a 0x12d62a8838b070e 0xf4c44883b30971)) (q (w 0x272449984750792 0x1b9c46e88f1141e 0x15442d586e10dbe 0x12d445885b30b96) (w 0x22e425a88b10a12 0xe1c1338327060a 0x32c3f683810716 0x21821d9c5d904a6)))) (q (q (q (w 0x282c30684b58882 0xecc2ec83050b96 0x11fc0d18b108973 0x10b430588830ff2) (w 0xe0428488b110c2 0x16cc2a8838b070e 0xf4c0d18a2c8da3 0xe1c1c0860b0ff2)) (q (w 0x24c636885510716 0x227443081ad14a1 0x1b9c5078a8b0a72 0x1b4449888b10b56) (w 0x12e44af88b90a5e 0xc142ec83b30616 0x94c3f68267064e 0x6b61c583870702))) (q (q (w 0xc160d6892b114d 0x1fc1b084291121 0x14c418284f7151a 0x229c2cf8533070e) (w 0x10fc4484305835a 0x14c4182851300fe 0xc160d688a70a66 0x13aa193c58d0521)) (q (w 0x26fc45843b38c32 0xe044af83050973 0x1fe2182c38b070e 0x210a275c44300fe) (w 0x135c109820f12ae 0x1fb444e85330a5e 0x17663b285ab0a06 0x13aa368c43d10e5))))) (q (q (q (q (w 0x14c42ec88b11256 0x14cc1c583870702 0x176618281ad114e 0xe2c29984eb13b5) (w 0xc142988381070e 0x522275c1ad114e 0x45c205484381ea 0x24c62d18b309257)) (q (w 0x13ac3f6851512f5 0x13ae41181ad114e 0x17cc2fd8603094d 0x5fc0f688b90b46) (w 0xe2c1c385310a6a 0x10ec4394933880a 0xd241b089fd12bf 0x17ec4088a8d08ea))) (q (q (w 0xe1c29885350b46 0x10324d9c4050a66 0x27f41f084750c46 0x99c21d82b510e6) (w 0x2a341a483610cc2 0x101410784f909ee 0xe1c29989330f2a 0x236447888230a62)) (q (w 0x6b445385d90dbe 0x64a311c3050196 0xd82026c051009a 0x26fe1c3804d0882) (w 0x276e027804b0325 0xa340c880ed16d1 0x99c0f582b5064e 0xe1c10789db0cc2)))) (q (q (q (w 0x13ac40480cb0716 0x257a193c58d060a 0x26fc1b087f90c62 0xc9c1ee8349009a) (w 0xe2c4998795080a 0x208c2988381070e 0x23644d988b911e2 0x229c18285d90dbe)) (q (w 0x129431180cb035a 0x168c2d388830882 0xe1c29884f9105e 0x6b445385330716) (w 0x188c4414327860a 0x229c19384f506ae 0x2b405b44f5835a 0xd84093866104ce))) (q (q (w 0xe1c107832709ea 0x58a05bc3050196 0x2cc0a480f701da 0x83c0c78193015a) (w 0x32c1c583870426 0xc140938415060a 0x2b61c380b70832 0x2b605684eb1011)) (q (w 0x208c46c88f11265 0x32c44185d90dbe 0x2b43ca81ad114e 0x2b41ab8860815b) (w 0x1e52056c1ad114e 0x27f447d8475009a 0x176436f882311b2 0xd7c44183490196)))))) (q (q (q (w 0x1360d688a7015a 0xc1427581dd1011 0x21cc0568051008e 0x7bc27b4047809a) (w 0x14cc298804d8a02 0x2b602381ad114e 0x2ce16089f31409 0x16342d1828f1172)) (q (w 0x1b8407f88dd015a 0x83c27585d91012 0x2b60d688a7060a 0xf8405989c3051d) (w 0x168c2d388b91106 0x177a05bc20f0b1a 0x22d453d860908da 0x14bc1c583810a6a))) (q (w 0x237405b804c8197 0x176440486e1127e 0x229c299853109d6 0x2b44398047035a) (w 0x22744ab84d6808f 0x14cc2978213041e 0x9b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,163424406791147737239764647940),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(20,103366240837765),(21,1044931881915957381),(25,103366241173637),(27,15089819494550180372486),(28,76171071275208273185276037),(32,1468220762757849127),(35,1925297),(38,1058473467928977508),(51,1031423831812808851),(53,8560081976655388745861),(54,7674750854955835465861),(62,77077581330140232613699719),(63,9187550532977523703905),(78,1585320401456799761),(85,990891434361176217),(87,4219248806174810695723536633364614),(89,1711471774397743231),(92,14021056788617746849869),(96,193520556285969),(101,8670924581130732798076),(103,140754603155688),(104,37783433305411991768375313),(105,968373436022988947),(116,163423802254450953630540414980),(124,689132662241525788),(126,74357129229057803179778183),(143,8560329705974398263431),(149,968373436358566035),(151,117658348617879),(153,9445786904820662419615),(157,15385134050509878386741),(163,6494042131301458313297),(165,8633922999994583105695),(170,1139531116677685405),(171,75564874335441879278264467),(172,75564874335441879278280851),(173,1008923426667438233),(180,168),(192,23690420325),(194,959366238378950809),(198,549711270947250233615007760526),(211,7674633757517367353480),(212,761192459732680839),(213,4685936921015491215398),(215,846776246755074181),(222,1315079681447600132),(223,1315106069726666756),(232,810742502202318980),(233,1026915284316102788),(234,1026919682631049348),(243,38388006945228844958466096),(244,126455515504774),(246,14094852773211485429791),(250,6494042136800291520647),(256,1769972931565568044),(260,140203504607356),(264,1026924081684324520),(274,129359047465727611898200076),(275,574473093641759578005508784260),(278,3468379745757912358932),(282,67705712652168438530211936),(286,126941269622481847775969294),(288,77380661420849021262217422),(290,140749300949159),(291,29319919505398866131550239),(294,8264857501485405077600),(295,16040902799),(306,4686022487209387999264),(308,16711483478),(315,139654688088190),(317,314474552969088160096706011160),(323,4612172463818771234852),(330,1720444882952806479),(343,114852565035825549130694684),(344,761192459732680849),(345,711654512695975969),(346,113260906021007),(347,1711437685778194461),(348,1067469673342738564),(349,8560329674634894049415),(350,1053946228801650850),(356,14314948152665208881180),(368,8633927506343123763357),(369,1153060604975915181),(373,14093884496543291498527),(379,1148546560659128482),(393,1148557005348339736),(396,8560320698775009263765),(400,74357461301979076927676551),(401,887298196832829572),(402,896305396087570564),(404,124804368744580),(408,1747442840008957956),(409,1459221259950268420),(414,1589822351347458070),(415,3579091736499086557206),(416,954875284611965060),(417,215421516141055859897210675204),(418,1026937276696404100),(419,1026937276964839556),(424,1468220762757849094),(425,262474119257666047147430658054),(426,9408884439714182586569),(430,123151745196057),(433,1035941177416278150),(440,631423777755100336306609701014),(443,981901280825409620),(444,15053020595190753755202),(446,923326993851793540),(449,932334193106534532),(452,986377388634980484),(454,15772344473),(458,15495751454661412421644),(463,887303695062114436),(466,140204712960173),(470,13208337187768711651407),(473,30830486412040401280090116),(474,8560320698775009263749),(476,139654017458350),(478,1044961022799618212),(479,139654017376430),(487,1585320400316006417),(493,123159329702032),(494,1071984270166769830),(497,262468981064678267941168398340),(501,38387896242242555669512224),(502,1116994974048518160),(504,671102871911718997),(508,77380661420850670529659086),(509,7707625167042290613441295746039828),(510,1531279404347629573),(512,77078245219249011094184093),(520,1058473471150563529),(525,1031423831812841620),(559,1044928033423687717),(561,1657456061760471120),(563,633901773896604307323358773420),(567,1135030266232471708),(568,484579704875981214396874133141171615416356),(569,1121526065091354820),(585,2555846082366163931527589801771038),(586,59243969834169127742054424),(589,4686035998008270110752),(602,15772426393),(604,16644923417),(607,222108194734179),(609,15436906723),(611,262470492037476332790507159556),(612,13134550210374361784388),(614,1720444884026613847),(615,8560081976655523029127),(627,257522661627167870579594543126),(630,9408961004756541432034),(631,619042261483807790925434208406),(632,544992735221399620),(633,187475122028604),(637,1148557009912176828),(639,8523422693281852891271),(658,36573843389496063554936863),(676,138554371768492),(677,130307430383788),(678,138554371571884),(690,8781690621112601616550),(691,139654017433774),(707,1585320400987086873),(712,574473397570256378651057537109),(735,1585336894333083680),(740,113260906135695),(752,633901773306272447823716139170),(760,614085967227608355171441229972),(763,1153061708313116862),(764,125906632220841),(766,1117003217701371920),(775,1751936540138848260),(776,138546787033113),(777,1751958533056086060),(778,188572754493520),(779,38388006927213896558690352),(780,1842008532686258180),(781,2576128491667288936085707345477676),(782,9445881522749001547966),(783,8117414156583860076691),(784,208915733127269),(786,3547445),(787,1148555360644874430),(789,3350797),(790,1153049059701104804),(791,1787965337157812228),(792,12618144956902162473030),(793,25692699076967891776733192),(794,3547417),(796,3547421),(797,3547423),(798,3350817),(800,3219749),(801,3252517),(802,3350821),(803,886471457437845056170932953120),(804,14352044320389790793794),(805,14499618272979467206722),(806,1783483730447679532),(807,262470492037476332793191841836),(808,1842030525603495980),(809,14794766178158820032578),(810,14942340130748496445506),(812,3350833),(813,1391681010038964244),(814,841831266974903526344485814276),(815,124825649627337670324174870),(817,235303877951589),(818,9445786912517847793809),(819,3252537),(820,1878069771070382116),(822,1585320401456832529),(823,3252551),(824,30225949706249592599789572),(825,262473514794756239832709087236),(828,815235655193903188),(829,2576128490155799620174094440783916),(830,80273342496875),(831,1878068121400131634),(832,810695765172363287),(833,92368775725188),(834,1026900988382969956),(835,109960961769604),(836,954843394345042004),(838,17114800360),(839,1878069769795043388),(841,4612176960270029594628),(843,103366241058837),(845,138555176460412),(847,3514711),(849,6896266878942124295345860362944516),(850,1134987379439861884),(855,3514721),(856,103366241001619),(858,1143994578694602878),(859,963850593599782998),(861,3416421),(862,3449189),(863,3481957),(865,3383655),(867,3449191),(868,3481959),(869,80273342496822),(871,3121521),(872,136904969494612),(873,130307430383793),(874,846776246755106969),(875,1860053722890649650),(876,1035908187637710950),(877,684627416702812184),(878,1008886589873487968),(881,117658348609669),(882,9408970012502665863330),(886,810728206269186100),(887,623997044066210344282984095880),(889,711616573504430103),(890,9408979016955825922210),(895,38386973832971928157290518),(896,702608274738061333),(904,13208413748962578186278),(905,114856402490096809503858748),(906,1616862093402554430),(909,74959193782878819228614776),(910,487325560224952354817216188726437334679653),(916,1153058409374793782),(917,38386973832974676936359956),(923,13208413752811003355174),(928,1612358492500041798),(929,1117012568181407864),(941,29319808824936074953621524),(942,12148039708),(943,8634116660276118233255),(946,25233924197),(954,2535571103424878000936832075251758),(958,14093884498193163231319),(959,711649014467035166),(960,267426484283635822124312592404),(963,139654017433777),(964,689133764974657566),(974,9150490364358582894712),(976,77078356106875737340190885),(978,1026940575633997924),(980,1540285504695230486),(981,1031427681311695017),(982,38388006895679902000275509),(984,563016480653590596),(986,140749636501661),(988,3579051200253008257049),(990,38386973864499874327928857),(991,15385147574503101579341),(992,1144031963700273247),(994,4464580493530640916497),(996,1031423831812767891),(997,7221384602531700378310817012285462),(999,8818336396986193051784),(1001,136905774579814),(1005,1053944579265732770),(1006,1035926878865449012),(1011,1603340847884836900),(1019,29319919496391666742583325),(1032,9408911461862038323398),(1033,1026919679208005684),(1046,1144039658134380649),(1048,125352446599222),(1050,125357748330601),(1051,56826191981916165036359704),(1052,1135032458745421929),(1053,4686036004055785652256),(1054,1153061706769121439),(1055,589330189420618157237992784041),(1056,15680218908594258329636),(1057,707149264204136581),(1058,860283745827127432),(1059,436899197472735254),(1061,1116972980930379896),(1062,4686036005155297280032),(1063,68916889132202542184505492),(1064,13909417055807135875151),(1065,114861087508179586827198532),(1120,12618036870511105556559),(1121,126451958226998),(1122,846776247090651269),(1123,1720444885033271358),(1124,14093884498192558907423),(1125,1540282755446382614),(1126,779213455781740692),(1127,1878069770868924493),(1128,1720444882952806462),(1129,69823140833611887920095368),(1130,1607845547359404080),(1131,99517748977817),(1132,3383639),(1133,1531271707766267929),(1134,3416445),(1135,3121505),(1136,4612235516962065334352),(1137,4612235516962065334304),(1138,37783433323428041827393568),(1139,131401304367238),(1140,1071984270166614182),(1141,1720444885033345086),(1142,186922815889428),(1143,15385147566807795408932),(1144,3383679),(1145,3137917),(1146,4686035992508430213151),(1147,140754468339869),(1148,1044962122512498852),(1150,4612235518062315241552),(1151,1053947327709200543),(1152,13208364209916567396422),(1153,1121506820214128692),(1154,98964100251700),(1155,136903425990740),(1156,16711360596),(1157,10268639316),(1158,136899398893592),(1159,8053751832),(1160,16711360608),(1161,136354542592120),(1162,10268639328),(1163,8053850136),(1164,905322491416313908),(1165,98966314844212),(1166,25703686248),(1167,140204712886460),(1168,423386199433068564),(1169,38386973832974677473402909),(1170,140204712886453),(1171,119687567288493311217205314),(1172,3137889),(1173,12617996332616565317651),(1174,815246651652620424),(1175,8781695141207319584934),(1176,1148557009174192318),(1178,10268442710),(1179,123709420675158),(1180,9445881521099733975199),(1181,141295700902008),(1182,2941271),(1183,3416405),(1184,2892117),(1185,1049422284114919448),(1186,29319661241973535297241117),(1187,3579091736498885148704),(1188,1589840494832894014),(1189,1720444885033402462),(1190,3449173),(1191,115465033918161135642271766),(1192,139648245416032),(1193,86871687036958),(1194,1153061709319864508),(1196,10268344374),(1197,1720444883556876350),(1198,135802303979668),(1200,98966315139124),(1201,85772175409180),(1202,900804048113532980),(1203,38387896264764402701156432),(1204,9150274193224595308596),(1205,1031427680909017257),(1206,103366240968851),(1207,117110606307475),(1208,84122572750871),(1209,846776247359185044),(1210,1585336894333050960),(1211,140754602557599),(1212,14093884498193632993367),(1213,136355212877877),(1214,9445881522749001416894),(1215,1053947328648847525),(1216,110511187230806),(1217,10268639318),(1218,12581165904211053658180),(1219,8191210140077483270291),(1220,257522057164249056065618214932),(1221,1026904286045216792),(1222,138554371571901),(1223,3514709),(1224,1148557009912512744),(1225,127554691555464),(1226,3449209),(1227,544992735221399572),(1228,614085967227608346375146864785),(1229,1720444882952871998),(1230,9445881512299748147345),(1231,1040442026653720711),(1232,22885113960),(1233,1044934630963486856),(1234,15771017241),(1235,12617964804669589348377),(1236,9445786897123208568977),(1237,64685205987628932890542096),(1238,12617900199),(1239,9298226493818341236872),(1240,1531270607113789465),(1242,8560320698775009566884),(1243,3449175),(1244,1724930340168548374),(1245,1724930340168548422),(1246,9445881522749001547998),(1248,226505905651792),(1249,186926976639058),(1250,76170960756909156876255428),(1251,130307430523045),(1252,1720444884832018526),(1253,208915598884965),(1254,9335106447525834768546),(1255,3137895),(1256,572025878461530172),(1257,194072191909948),(1258,4612235510913610252320),(1259,1134993975838171159),(1260,15385147564608570400813),(1262,1121527164602982497),(1263,210562987049040),(1264,4686035998007330529311),(1265,102767402575407293557022802),(1266,1121523316177813670),(1267,3121509),(1268,208915733127276),(1269,1148555905367113890),(1270,1531270608053510173),(1271,140754200363239),(1272,77077655090074037624520852),(1274,4612172460518827065376),(1275,187473242865696),(1276,117653515968537),(1277,125352715067446),(1278,1540282755446382662),(1279,37782510954693659118010390),(1280,188572754493472),(1281,116553870123033),(1282,103915996954748),(1283,1053946228331790493),(1284,9445786904819991306397),(1285,16712032409),(1286,71031070312846811596652631),(1287,3481969),(1288,810733700538114069),(1289,1711436586065633340),(1290,574473397570256365456716374036),(1291,14021056788617746677780),(1292,77380661348778228520837277),(1293,4612235504316674703380),(1294,4685909891720541683732),(1295,8191210155471250104470),(1297,125357748363373),(1299,810694665794953237),(1300,38388006841633956014825497),(1301,3547447),(1302,4058752123909030936608),(1303,3984965147614192730144),(1304,8560194581487600410695),(1305,1585336894332600351),(1306,900805693085523989),(1307,139104933036264),(1308,139646432878617),(1309,9445872512250003554485),(1310,99515734925349),(1311,886468435123296013548869959702),(1312,4612235516961259929620),(1313,208915598770259),(1314,14021056788619290386452),(1315,1855551773201834004),(1316,109960827248721),(1317,14610298737421724516418),(1318,1053944579265675409),(1319,139104932921575),(1321,9335097462319832473764),(1322,1720444882952634419),(1323,12751183921),(1324,9445786907568770375825),(1325,8633932013791847137425),(1326,9445872497403912167572),(1327,563016480854794300),(1328,572025880273813564),(1329,42374213577183543791396743290506854422),(1330,4464580491881843695638),(1331,75564874335441879278280861),(1332,4686035992510107934751),(1333,4686036011203080994878),(1334,1035944471051493460),(1335,1035945576267300947),(1336,9076843046387410083975),(1337,1153060604975792276),(1338,77681158607051135160295560),(1339,124807187701924),(1341,140753260421244),(1342,124806717800596),(1343,77380661420849018577494191),(1344,17180385341),(1345,7674638255618496987271),(1346,1031423832416747653),(1347,13208364209916567396390),(1348,544992735355641876),(1349,13577375654783514107952),(1351,851250156950986856),(1352,38388006850642804537008153),(1353,954848893111279751),(1354,136904970150057),(1355,1139539361270186146),(1356,7896021713497137275014),(1357,125355601207437),(1358,1720444883154198590),(1359,15053020599039849799746),(1360,1585320401255530527),(1361,7822306782151550607506),(1362,186926976655445),(1363,202317321011248),(1364,105011816611870),(1365,38386973864499874327953428),(1366,8191210140077483237511),(1367,16712032469),(1368,14093884489946423025695),(1370,9445872513899875115196),(1372,5030552625516973389041000359534712),(1373,53199119352651849338519687),(1374,193520556679200),(1375,13577290084190966644815),(1376,1148557009710989471),(1377,36573843403006862436851734),(1378,138553766912067),(1379,208924121587772),(1380,1711437685778587708),(1381,25502392427),(1382,208915598368797),(1383,22817710147),(1384,140204713017532),(1385,1603340298196131876),(1386,208915598286893),(1388,37782769240641937435402317),(1389,103915996545052),(1390,13134568226422474448964),(1391,210015244607582),(1392,8781695141208057897161),(1394,1720444884026376251),(1396,12064648055249806393410),(1397,981902380337037398),(1398,9408947493957323702462),(1400,4686035998008270094368),(1401,119688342092277903713206338),(1403,140754200355045),(1405,12617949347),(1406,138000857333908),(1407,99516809453716),(1408,1153031467916574736),(1409,9445687828371732676624),(1410,123323420585954960199925792),(1411,208915598770267),(1412,74357498236005667501834374),(1413,3579091735399373209620),(1416,4686022494356415168544),(1417,7895918079571503816727),(1420,136904835915944),(1421,544992736026804256),(1422,37783433354953239218593817),(1424,1724945734069534770),(1425,1724947384947744828),(1426,1585320400517308441),(1428,3579091736498884837398),(1429,130307430326444),(1430,125355600846953),(1431,4612122919273859874848),(1432,1148557009711120574),(1433,124826276897696021939372087),(1435,15089778950056423038980),(1436,193520556310545),(1437,12618009843415648559126),(1439,12617996332616766644255),(1440,544992736026689568),(1442,4538335942979289874454),(1445,8560320682280187363476),(1448,1585320401456848913),(1453,1031427680908943508),(1457,3579060208549291597846),(1458,3579060208550902226973),(1460,981888634763567250),(1464,1787984030600568836),(1465,8707908163812835532964),(1468,139104932577468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722680,get4 s2722680 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722680 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b610f82230995 0x193a05bc59d1321 0x141430b41638476 0xd3c08e8a3e835b) (w 0x6f4321864c83bb 0x84e2c6828c83df 0x173a182c9270959 0x2abc43943278b66)) (q (w 0x25e438289b71196 0x220c2a8847f022a 0xd7e2ce85a11172 0x20221b0c43f10c1) (w 0x22421c0ca7b134a 0x167c453835f06c2 0x1d4c41183810b5e 0x24fc4f1435f9416))) (q (q (w 0x9ec381889d06c3 0x154429783e112f2 0x14cc298807f114e 0x182c44886011172) (w 0x1b441af8607116a 0xe063a984311106 0x21cc20889cb1139 0x218438188dd0b66)) (q (w 0x232a1c3c55112f2 0x26dc1c3884d027a 0x154423f89790e0a 0x220c2168860827b) (w 0x1fc4538381027a 0x181c45c8891116a 0x14cc29886010c16 0xb0418b413d86be)))) (q (q (q (w 0x16cc59185e686bf 0x2a5409e43818aa2 0xf841fa413d8fda 0x14f429d864e870f) (w 0x10464dd89c88717 0x10563a9813d0971 0x1066241855b0bc9 0xa561d482950811)) (q (w 0xea653281391511 0x1efa25cc5b31391 0x283445844eb87c2 0x105227ac415027a) (w 0x2cc14944b5896a 0x12d625a88908167 0x1406411813d12f5 0x3dc2f8452f9012))) (q (q (w 0x27242be84e48a63 0x56c43945338aa2 0x208c14b87ed14ca 0x4f445884a9082a) (w 0x14d625a88b908fe 0x299407b810d0be1 0x56c50288730196 0x202429a8a6b0fda)) (q (w 0x12a420a820f0a02 0x11fc09e88b1080a 0x210a065c4b51172 0x1dc05e420f80de) (w 0x16d423e86928a03 0x4342e885d50816 0xbf418685f10582 0xf841fa8405008e))))) (q (q (q (q (w 0x1054254815b10e6 0x11e09e84b50412 0x11c3ca811b1585 0xf8454483f5004a) (w 0x23643f6815b10e6 0x1b8436f893f11ba 0x105440484f50b56 0x4f445884b50952)) (q (w 0x18ba023c8230196 0x76c0ee40cb823a 0x208c15280468413 0x220a023c13d1162) (w 0x11e20a8047071a 0x4f4458850b0099 0x14bc3f680470a06 0x13601f80e8808f))) (q (q (w 0x2e605c853f0af5 0x17ea09ec32d07e9 0xb5c427438d88c6 0x182418b441581ee) (w 0x180c4bb446385b2 0x12d623188bf0f32 0x1cf43ab83130eb1 0xbae2dd82ea8627)) (q (w 0x12bc0718195000d 0x17a2003c0c3000a 0x1d8a061c5bb055a 0xb0c2e944f585be) (w 0x94026452f8b6e 0x24fc46c83f50812 0x16ac53286e10dbe 0x1a026c00507c2)))) (q (q (q (w 0x23643578409007e 0x16ac53286df0dd2 0x2814149400787c2 0x1e003804c8a6b) (w 0x1362ff8609112d 0x14ee02389f10621 0xbda0e8c54703a1 0x11c10a42f7808e)) (q (w 0x174e02388fe842b 0x28222ecc0470f41 0x11c3774617808e 0xb8602382e08c47) (w 0xaf2330c0471389 0x11c50342bd808e 0x1bbe02386f48da3 0x4ca37ac04712fd))) (q (q (w 0x11c54b4133808e 0x1e5602389cc8ea7 0x3a332c0470cc9 0x11c4ce400f808e) (w 0x178602385e08f43 0x523f6c0471499 0x11c00c4015808e 0x1fe602389f08033)) (q (w 0x296a404c04714b1 0x11c4d44823808e 0x213e0238a18905f 0x52a3edc0470fb5) (w 0x11c41f414b808e 0x11e023875e907f 0x1b5a3afc26f0dad 0x90c15e48618536)))))) (q (q (q (q (q (w 0x21ce301853b062a 0x17da3afc5b70ebd 0x220e3fc887390e6 0x213a448c2530619) (w 0x28f42ea484f8c06 0x184c164489d91de 0x175410f81bc8593 0x87e46e85390cd2)) (q (w 0x229e188825b1409 0x1f6a458c1b915fd 0x180c18a83110596 0x1d6439a874b05fa) (w 0x237444e48b58e72 0x2a2437080d5113b 0x22e63ab85390b56 0x37447788b10ec5))) (q (q (w 0x16ac54486e101aa 0x22e4262882713f6 0x20a2458c8b9054e 0x23ee3ac88b9854e) (w 0x1cf247fc2830ba9 0x2a22499c2a7054a 0x24cc4abc73f144e 0xa9439f48b19162)) (q (w 0xaaa4afc73d1267 0x13c419689270cce 0x9e409b800507c2 0x77445542ab9162) (w 0x3640eb81e10c5e 0xa4c12d8adb03ee 0x49435281c50a6a 0x219403d85f10242)))) (q (q (q (w 0x249c321821f0f32 0x1b0c1fa832f065a 0x1b8436f893f11b2 0x10141f980d50b56) (w 0x9e400285a907c2 0x22c40b482ab0952 0x180c43941dd9512 0x1e7c3f282ab8ff2)) (q (w 0x16ac44e86e08a6b 0x180c45346678a72 0x1e6444a84b505fa 0x7741f885350cce) (w 0xa9455441dd88ea 0x19a447f821e896b 0x209a10fc8dd0a72 0x1fe64068535854a))) (q (q (w 0xcb44938643043e 0x1b8449f83f5065e 0x77400283e10b56 0xeac55f41dd9512) (w 0xeae29c8b070926 0x21ce44a844110c9 0x283c1fa832d0756 0x1b84373893f11ba)) (q (w 0x7741f085ab000a 0x190c10f41dd9162 0xcbc19686e1124e 0xf842788a890b56) (w 0x1104433421f800a 0x22fc10f89508757 0x199a0eec8b103ba 0x1f44441421f81aa))))) (q (q (q (q (w 0x35410f88950c06 0x220e16a82f6843f 0xc42453c315062e 0x96c13082bd05ee) (w 0x87c54448a7914e 0x237447f88ee843f 0x14e42d586e111ff 0x1fea493c8011512)) (q (w 0x237447785d50506 0x110429c85ab0dc2 0x1fe42408a89124e 0x7742408475043e) (w 0x120445889511162 0x2af433941dd83ba 0x16ac37486af0636 0x8e40b582ae843f))) (q (q (w 0x2e42ea857315aa 0x9418d86730d26 0xa4424a85d48507 0x1d345ad81c70582) (w 0x87c2558282892b 0x9423b847d04f2 0x237449f83e109e2 0x16ac3738a0f0dc2)) (q (w 0x2d6c06e8ada9163 0x22c4493c8a10eae 0xf844cb816901aa 0x106c3b648b183ba) (w 0x1d74453497b9116 0x22d406e897b0c06 0x16dc164475d81aa 0x17542b98ad50472)))) (q (q (q (w 0x1a4c1c780b909d6 0x9424a80dd0ce6 0x283c1fa8acf0656 0x1b84373893f11ba) (w 0x9e40b483e10b56 0x1d74247848b01aa 0xb5c3bd423982d2 0x1d6445180dd16b6)) (q (w 0x8e4493475d81aa 0x5a40ee80d50eba 0x15c31942399162 0x8e611c8a888ebb) (w 0x8e439e82a512ad 0xc5c13082f69163 0xa9c51349278622 0x8e654482391162))) (q (q (w 0x9400280b90ce5 0x6d40d882908173 0x237414188a09163 0x24fc1fa86e7141e) (w 0x255e1f085ab0dc2 0x16342c985370719 0x29f414884db060e 0x229c4ab81c716b6)) (q (w 0xcac012821f0956 0x1b9c49f8a0f07ea 0x11f423b85ab0dc2 0x22c413c847507c2) (w 0xcac389438d81aa 0x268437083f511ba 0x2d6c53e82c10b56 0xe344458895038e))))))) (q (q (q (q (q (q (w 0x35445882ab07c2 0x239c53142ab88ea 0xafc08681250b1a 0x27ac0a9818f0322) (w 0x96c13382610fb6 0x20321c6c2fd061a 0x94c05c42838506 0xbf41c6830d0ef2)) (q (w 0x1b8446e893f07c2 0x3942d586e7141e 0x94c25a830c92af 0x23744ab87990172) (w 0x24fc1fa86e7141e 0x12d61f085ab0dc2 0x193c31e82550349 0x2b542db839306f2))) (q (q (w 0x1405c85d10baa 0x87c3738a0f11ba 0x1b8449f83f5004a 0x255e07283e10b56) (w 0x4dc25a82c10a6a 0x255c17e8a56896b 0x4c352877f0172 0xa0c25a8017001a)) (q (w 0xfd4012821f0956 0x1b9c49f88dd141e 0x11f423b85ab0dc2 0x4dc23a83e10902) (w 0x77411c81690556 0xa0e22087fa843f 0xe343b644ab9002 0xe3649386030f22)))) (q (q (q (w 0x111c4a9884f12c5 0x1034086814900f6 0x11541c98493075e 0x23641fa85d10baa) (w 0x1b8436f893f11ba 0x16a420283f30b56 0x11d41c682c1000a 0x213c3bc438d87c2)) (q (w 0x11d41c688950f32 0xe4e13f85d4871b 0x24fc46e83f50d26 0x39c1f085ab0dc2) (w 0xe3429a848b091e 0xaac10f84ab01ca 0x8e40b480d503ba 0x4c15286ca871b))) (q (q (w 0x12ac1c68017001a 0x5a40ee82ab043e 0xa94414421f8472 0xaf21c6c80f0557) (w 0xc5222ac1c70c5a 0x2d6c15e87db05f2 0x94c30b44938bf2 0x203c07280b90ef6)) (q (w 0x11dc3e0860d0926 0x16a420284a908fa 0x23743ea88a301aa 0x24fc1fa86e7141e) (w 0x5a445f85ab0dc2 0x2e61f0821f03ba 0x2d6c53e82c10e25 0x2e44a841dd838e))))) (q (q (q (q (w 0x1b2a05cc239043e 0x87e00b800d0026 0x24ca05cc0b91511 0x2bec49342398552) (w 0xa9c3fa849385b2 0x17fc0b485cb0626 0xc3225ac0b90472 0x18b62e985358fb6)) (q (w 0xa4c14781c104e2 0x1fd2389c7d501aa 0x12d447d477f854e 0x176413887da896b) (w 0xb6457d8293051e 0xbdc3ed83148bb3 0x249c16e82cf0f33 0x17fc249484f8bfe))) (q (q (w 0x254e3d1884e8927 0x254c152821f109d 0x254e05c81690926 0x9cc09281c50d69) (w 0xfc414785f10526 0x16a420283f305b2 0x7fa4abc4a90fe6 0xe324b1c14b0386)) (q (w 0x255e20287c112ae 0x17842fc85c108cd 0x118c12d82e30fb6 0x225c1c6846785b2) (w 0x1fcc3ea8957009a 0x13605c84b512a6 0x64a05cc1c903f5 0x2a609280a9031a)))) (q (q (q (w 0x6363fa80e10e7d 0x77641381dd1039 0x12d60e3851d1695 0x3543ec866703b9) (w 0xfd419588dd1512 0xf842d586e1127e 0x178603a871e83bb 0x1c6247cc51111f1)) (q (w 0x77c0fd495387a6 0x25ee2a385da92af 0x284439980e50e79 0x2d041e9870a92ff) (w 0x267615387569323 0x180c45349a1904e 0x26a62f887e4934b 0x1e624d9c1c711f1))) (q (q (w 0x1e6649382cd05b6 0xa9440d49bb8c06 0x2716154873e937f 0x1e9c3ec89bb0ec5) (w 0x14d60a985349377 0x2a2458d83a9000d 0x1252003c9c5009a 0xcac37088dd0cce)) (q (w 0x2a2427885ab01aa 0x5a41f0873d0626 0x1e00382a7054a 0x2a241d4c0d50be1) (w 0x12a42d4840507e6 0x18741e184a6892b 0x12540b444f192fa 0x125230eca65021a)))))) (q (q (q (q (q (w 0x1a24aca65021a 0x152003c04d0c3a 0x1cfa30ec1df014e 0x26943fa47018e02) (w 0x5a4003881b0f4e 0x1cf429288b4939b 0x1340b489cd054e 0x4345324525800e)) (q (w 0x273645889a4916b 0xfcc54480d50be2 0x299408685a9080a 0x12ac026852502d2) (w 0x1b6a292c0070a4a 0x276e39980ef0202 0x1e2928007137d 0x1c29280e51375))) (q (q (w 0x1e5448525054a 0x125444b452591f6 0x1c3f98525009a 0x1e00385250756) (w 0x13623f8139095d 0xeae4ad829f0a65 0x10141f984a90895 0x272c40e45258b52)) (q (w 0x35438082d716b6 0x1b840b485b311ba 0x1d3247dc0070b56 0x2a3c06a8b5b1396) (w 0x16ac37088dd0b66 0x1c47d8169054e 0x644024818e91f7 0x18b60a9862c9377)))) (q (q (q (w 0x26ee31685d31375 0x24fc1f088fb07ed 0x5e247dc5ab0dc2 0x1dfc39e49e38c5a) (w 0x25247dc8fb13e3 0x5dc18683a304ce 0x278e31685d313c6 0x1d5c233c60908cd)) (q (w 0x209a4f9c74b0e72 0x23ec40d87a708ce 0x27cc15381690a4a 0x27c40b4852511f6) (w 0x23ee16c8a5c8a4b 0x1e420eec5cb03b9 0x1a1a126c9a9049a 0x7c40a48121024a))) (q (q (w 0xa4c0e281c10296 0x934220878b0882 0x10141f98293038a 0x12fc3af49f38b52) (w 0x150433d861b11d6 0xaf42e782370a72 0x23741f089f30582 0x13ac32a86df11e2)) (q (w 0x12242d985ab0dc2 0x12440ee8005091a 0x2ca0eec00708fe 0x23740ee81b10416) (w 0x2ce00385ab0dc2 0x934220846710c9 0xfcc14981b1038a 0x11fc24885a9080a))))) (q (q (q (q (w 0x21ca0eec0b3000e 0x2cc0ee820b85b2 0x2a24003847f01aa 0x14743ed81fe8167) (w 0x5a20eec1c70bf2 0x522059c5250166 0x1492126c065024a 0x2cc003847f0956)) (q (w 0x122613085d28167 0x4ca25fc311062e 0xb7416784eb8fb6 0x7c4186461b897e) (w 0x524547867b8526 0x29ac53282e7021a 0x5a429280b3000e 0xfcc45a89a890e7))) (q (q (w 0x19ea4d4c5a9080a 0x4344eb81490ba6 0x299414981c10362 0xa4c0d889a908ce) (w 0x2cc24a88730416 0x119a105c1690a4a 0x1940fb449595f6 0xfc4105487383be)) (q (w 0xfcc45a85f08417 0x2cc14185a9080a 0xfc410581690a4a 0x82e2a281bc8167) (w 0x35e06b80df0c31 0xfc640d84411029 0x4f2292c06f0d0d 0x1b4429a48b5927e)))) (q (q (q (w 0x1c23f83f08a6b 0x26a615486da800f 0x1e05980071389 0x2a244e2c10d0751) (w 0x16a420283f314ca 0x1cfc00388150882 0x1e0b480b30552 0x1e00382a50165)) (q (w 0x2b1c1608891154d 0x11fc173888f08ce 0x23c450785e50bce 0x1b8436f86e711ba) (w 0x14a429687c70b56 0x1c40380070fd6 0x22cc4e185d88167 0x1b8449f88dd1596))) (q (q (w 0x201c3f583e10b56 0x2ce00380b3116e 0x1b8433f826d1041 0x14ac1f0852d0b56) (w 0x13e2003c0070166 0x1d52059c4fd077e 0xafa1dfc77701ba 0xe426e45d9819a)) (q (w 0x1dec06e87589123 0x27ce2f8875493af 0x28163b680dd0e95 0x1a7c357804d1195) (w 0x8ec11182c8809b 0x252c2e885cd055a 0x342111c5b3118e 0x14544f740d18582)))))))) (q (q (q (q (q (q (q (w 0x28260e18a52940f 0x212a367c6cf1425 0xefa505c121024a 0x88a506ca410882) (w 0x237438385d102d6 0x232c59486990d3e 0x16cc1f0847f1242 0x23144b989e282d7)) (q (w 0x12dc188422385ae 0x24b425bc5d31376 0x314098879d009e 0xb5c2208223118a) (w 0x283400387cd080a 0x5ac449853910c6 0x1e5c2d983e1021a 0x316003882514d2))) (q (q (w 0x3dc20283f30899 0x4c600387cd0446 0x154447589cf150d 0x267c0eb82e71152) (w 0x12dc130892d061a 0x5ac44981310f3a 0x3dc4258755022a 0xb5c462822301de)) (q (w 0x209453487970f9a 0x244c1df4131800e 0x290225bc5391482 0x17c406a892d8a72) (w 0x224c0b581150eaa 0x16cc0628131096e 0x1c41283e107e6 0x27ac20040c5880a)))) (q (q (q (w 0x1f344d24131842a 0x100600380c5117a 0x4c225bc11b1675 0xbf4186826104b6) (w 0x19a434c497385ae 0x120414988cb0372 0x25cc097879701ee 0x10143e6810d05ae)) (q (w 0x7f2097c0071126 0x6644f949cf83be 0x12044908b2901aa 0x4bc4b987970236) (w 0xf841f984011126 0x22f420287cd104a 0x111a097c007018a 0x7fa4f1c40507e6))) (q (q (w 0xf5c04b81c506de 0xb5405280b5017a 0x17f4133830d057a 0x1ddc3e681a10e5a) (w 0x29415e49f385fa 0x1cb4133830d017a 0x28363e683c907a6 0x28344fa8a57145d)) (q (w 0x27cc29c844b00f6 0x224c20283f313c6 0x1e5a225c2fd000e 0x224c22589e396ca) (w 0x22f409787770802 0x1c41283e1018a 0xa4c0e28a0a818b 0xa2c0fa884a825f))))) (q (q (q (q (w 0x7d60a480ed01f6 0xb9429888c51415 0x4be09785f08803 0x3b407d80651095) (w 0x1d0a0fac5f103ea 0x119c449444b893a 0x2f4396449d8f9a 0x1f6c03280490a63)) (q (w 0x9c454c83c907a6 0xa3c09785f1095a 0x248446c80d50d4e 0x1f3420283f31196) (w 0x124c45e49f38952 0x27ce16c89f308fe 0xefc0cc82230f2d 0xf844908b2901aa))) (q (q (w 0x24e2509c7550f9a 0x24ec3cb85bd1476 0x11d423f8481117a 0xb6426289f31426) (w 0x2a0a49cc8bb093a 0xf24506872d0612 0x1aa425784ad0342 0xfdc425893f00ca)) (q (w 0x35407680fb08fe 0x4bc25f8777117a 0x1e5c3aa8401109e 0x12a449c811b022a) (w 0x31445d82d9093a 0x1f3441283e107e6 0x7da062c405000e 0x17ec03782490486)))) (q (q (q (w 0x4be12683011096 0x9340a4806f1095 0x100607b82228603 0xcfa20dc0f70835) (w 0x282c23a806f141a 0x10141f985f1025e 0x16342c982fb1126 0x7d450580fb150a)) (q (w 0x1e5c17e830d057a 0x22f420d877716c6 0x19c489889302d6 0x71c1f0840507e6) (w 0x4be3e685f90fb6 0x23143e6879d03b9 0x71c16b829301de 0x106e0308aba83eb))) (q (q (w 0x1c44f81f510c5 0x136c1398aa283eb 0xb041498a77051a 0xfcc52085d10a6e) (w 0x16cc4d288bc893b 0xfdc4c786fb093a 0x1f341f081f5077e 0x7d6003889f038e)) (q (w 0x15c506c1dd10c5 0x1ddc1df819f0c66 0x22f4240879712e6 0x7d4449816b1426) (w 0x1f341f0812f0eaa 0x4be00380c5113e 0x3ec42580651419 0x1e5c3aa80670602)))))) (q (q (q (q (q (w 0x4bc086811b022a 0x31444f87cd104a 0x1f6c2314067800e 0x22ec44f87cd0bf2) (w 0xb9436a412f800e 0x22f4560879683eb 0x284c23a847f0902 0x224c4f982d90426)) (q (w 0x22ec44f81c7025e 0x294c10a412f800e 0x136c1cd83408603 0x294c2a3851d0bbe) (w 0xa340a580fb0b26 0x17e43ed829314ee 0x4543cb875505b2 0x19c45d812f0236))) (q (q (w 0xfcc062889f038e 0x19e00387cd104a 0xc02062c5170575 0x8fc3ca87ab14ee) (w 0x1474097c1fb03fe 0x255a15dc1c700f6 0xd419182150f3a 0xa3426c8a5304e6)) (q (w 0x1f343d5829314ee 0x2bfa180c51d038e 0x9cc292439b81ee 0x136e2e9831088c7) (w 0x1e2a292c44300cd 0x22c440a8a690802 0x1584276440181ee 0x12043c544ed8a2a)))) (q (q (q (w 0x13b446582e10262 0xcbc42e84bb0686 0x1af41fa87e70996 0x272c52086f7129a) (w 0x19a434c816707c2 0x1a1c126878a8dab 0xa3c46582730902 0x175419782c10686)) (q (w 0x263c37c83f707ea 0x15f426586c10d7e 0x288c33486990daa 0x7040e2886710b2) (w 0x22c4200839b0372 0x141f0816701ee 0x205429284c500ce 0x93423181488687))) (q (q (w 0x288c520439b8522 0xf841cd840181aa 0x19ea1cdc5b3098a 0xac40a4871f01a2) (w 0x6c40e085d30802 0x11fc0b5810d0736 0x29a43b388590f16 0x34626283e10b66)) (q (w 0x8a41e985e103fd 0x13b42a7821511fa 0x12f442e851500fe 0xb042ea86f10dae) (w 0xde410486188737 0x145434642099182 0x824231c85d0803 0xcb41cd85b50413))))) (q (q (q (q (w 0xfdc1fa80e301b2 0x1bdc46c86c3129a 0x9ac13885d50de2 0xa4c53e82910582) (w 0x131451183e11162 0x4c30088a684d7 0xe6e07680fb0d0e 0x1bdc35e87e708c5)) (q (w 0xcb410444639396 0xfdc1fa80e301b2 0x16d426586c1131e 0x1a6436284630afa) (w 0xe6c13581b90cd2 0x219c3b388591446 0x141f0834301a2 0x205429284c500ce))) (q (q (w 0xe742a640d190ca 0x29f426c84d70466 0x3660e3851b16b6 0x38e37888f111d5) (w 0x135a104c0d910b5 0xc2c22a42338572 0x19450a81ff14ee 0x9ae2d987bb0dba)) (q (w 0x29dc032861d0579 0x1e2c0868349036e 0x5ac50e8a150d0e 0x9ae2d98a6904d6) (w 0x9ac433851b0d19 0x3ec221885b0a36 0x205410480d501da 0x216a104c06701a2)))) (q (q (q (w 0x21940688209038e 0xc5a068c067088a 0x2bec14682710fb6 0x29ca104c2d90c0e) (w 0x34410481b10c0e 0x181c26d426b80ce 0x1d9c42c8b650f16 0xa2c22183e1102a)) (q (w 0x7040d8826b01ee 0x34603380d10412 0x4be0e38993025d 0x346033844501a1) (w 0x1b5c543829b11d5 0x1e2a104c6c311e2 0x1f6c099886514d2 0xa44138881505aa))) (q (q (w 0x2902135c8b10526 0x3544328a230b66 0x19c1f0860b04d6 0x145430589ee84d7) (w 0xb0427983f68687 0xe6c57d89a48737 0x219451189cd01aa 0x112413583e110ce)) (q (w 0x9ae068840507e6 0x1b5c272829b0bcd 0x1f9c35c86c311e2 0x217214dc4bd0aa2) (w 0xf842d9829b0686 0xa6c4d288668537 0x19c40a88651446 0x216c13581b90362))))))) (q (q (q (q (q (q (w 0x34420283f30892 0xa6e16c849484d7 0x34420283f30892 0xd415c426b84d6) (w 0x16ba01ac4d909ae 0xd42c582b98c16 0xfcc0e3851b01b2 0x163401a829081b3)) (q (w 0x181406c43438b16 0x71c1a185af0892 0x10141f9826b0a36 0x1f9a06cc0d100ce) (w 0x2c84572426b8d72 0x362137c5bb04de 0x231a1cdc067087e 0x1bc447886d7053a))) (q (q (w 0x1d3c03f84bb1396 0x153c2d9847f07c2 0x5ac13d855104f6 0x1cfc03380d90a3e) (w 0x3443a587570e9a 0x1a4062429d8736 0xa743468758818b 0x34403380d90a3e)) (q (w 0xdec1a388d2853b 0xf7412187870772 0x1a40f1899f06b6 0x181c51d85ae88ab) (w 0xa74231c51f05b2 0x1bea14ec06701b2 0x27ec4e58a41009a 0x11fc2d9881d07c2)))) (q (q (q (w 0x852026c8271036 0xa3c14982710382 0x2812276c2e1092b 0x1e443dd80d50446) (w 0x222c2d98a69125a 0x273a292c3e1112a 0x9cc12d86a500d2 0x1de414788c509da)) (q (w 0x35406e88b115b6 0x149423f816b1242 0x147c068804d022a 0xa741cd806701b2) (w 0x106e131841a809b 0x149628f868d112d 0x147c39486011051 0x181603380d9009a))) (q (q (w 0x1ad230ec6011159 0xb5c46286b108aa 0x1f4c2d7861d0ef6 0x664594467b8a3e) (w 0x1c4c3e0879b0d4b 0xf84202877b05ae 0x45428f868d01ba 0xf41e683528d73)) (q (w 0x19ec0cf86330966 0xfdc49f86a907e6 0x1a44d189ba8cf7 0xb5c46286b10d6a) (w 0x7410546c18faa 0xcac32189890f02 0xf2456c83731496 0x67c31984b300ae))))) (q (q (q (q (w 0x19ec25e86c10ef6 0x147c20288a30f82 0x248423b847d08ea 0xd2449f86a9022a) (w 0xfdc34588d9134e 0x1341cd85250d72 0xa74002806701b2 0x147c34683e10c0a)) (q (w 0x22fa105c06701b2 0x147c026820b0d1a 0x364231806701b2 0xdb4311404d80ce) (w 0x71c25a8a7d0417 0x15540ec84e4853b 0x118e29f87748737 0x127225ac0790e5d))) (q (q (w 0x1b6c2d986fb01de 0x1a40398759131e 0x1d5c0ee868d07ee 0x3540e3851f0e72) (w 0x674319449d853a 0x1b7439280ef0eda 0x15c034807300f2 0x206c3dd811503ba)) (q (w 0x272292c0d507c2 0x24fc38c847f0d52 0x1a341fb80791052 0x147c1f087a703ba) (w 0x10fc14e852501aa 0x7740d184b48c0b 0x5ac23f87d11652 0x1cc225ac11507c2)))) (q (q (q (w 0x15c03c86330346 0x12d434687d503ba 0x12742928605022a 0xf8421f829d01aa) (w 0x19c06c851f01a2 0xb6441b429d809a 0xb64146449d838e 0x1b74292c273096b)) (q (w 0x14943654605838e 0x1c34358801a8c47 0x6e0cf81a305b2 0x2ca423f85250d69) (w 0x181431181150036 0x1cc03c843f093a 0xa7409780b700d2 0x36428f804d038e))) (q (q (w 0x6e068806707c2 0x1fea026c1210dd9 0x1a3440740678036 0x3664c283f481a3) (w 0x3644c7857d0cc5 0x4be29c80d987ea 0xa7600d800712c1 0x19c003843f1015)) (q (w 0x1204352449d8036 0x20040b580d08a4b 0xa7439e8115093a 0x202c40680670a3e) (w 0x34600d87f5000e 0x11c20b5c607140d 0x1114033429d8afa 0x6c39e80071016)))))) (q (q (q (q (q (w 0x188e22287fa8c0b 0xd3c1bc80d71241 0x22d43a084cd0696 0x181c50388050fba) (w 0x1a7434f86c90e0e 0x203c23f88cb0d32 0x200c033851f016e 0x202c068800507c2)) (q (w 0x45424e8801000e 0x19e00d87f50c0a 0x12b449080d7153d 0x1f7429984cd03b6) (w 0x1b243538707100a 0x1a7446c869f140e 0x203c23f88cb0c0e 0x454033851b016e))) (q (q (w 0x34424e88010c0a 0x1fd4003880b000a 0xcb406c401b8036 0xd0433040678a86) (w 0x71c1a185ae81a3 0x128c22540d98a36 0x2d6c53b80348683 0x12760e382128897)) (q (w 0x14740e4833909b9 0x72419c80390a87 0x181622288148073 0xc12331c715150d) (w 0x8fc0f44305953e 0x98418589ba83d3 0x19ee0038914847f 0x209234ec2530af1)))) (q (q (q (w 0x1ad63aa86a58546 0x5ea35cc0070036 0x5ee130830b0c5a 0x182c35cc67b0d71) (w 0x1b041ae874a8d83 0x183233dc67b0036 0x23f2360c4a90bc6 0x234c40883c90a9e)) (q (w 0x12f41a488a90a2e 0x236436b840d0976 0x12ee29c89cb0de2 0x1bdc35e82810995) (w 0x17521c9c5390726 0x1afc37d84cb04fa 0xe4c1fb8691131e 0x4bc19584bb0afa))) (q (q (w 0x6c13683e10a72 0xe213ec00710c6 0x22ec13e889f0286 0x1c431807b021a) (w 0xdcc1e087428727 0x19cc28e808f08a6 0xfd444f80bf0656 0x24fc13e8267017a)) (q (w 0xf2c34c80e70e5a 0x1ddc0cd83c9079a 0x2ca419f88cb1242 0x282c3cb848116ca) (w 0x1d54431807b0726 0x209445d884907c2 0x19ec08686c1117a 0x209415180070036))))) (q (q (q (q (w 0xc8a1c9c0070036 0x7ec26e85430096 0xa142ea81b90a6e 0x96c29a44538a3a) (w 0xb04162830d0eee 0x9f444f845388a6 0x63c063886300f6 0x11d431286fb0326)) (q (w 0xfdc4908695131e 0xfcc17e85f101aa 0x1f3425483e1080a 0x9f600d826d000e) (w 0x1e5c24083a91241 0x1b0445e882504fa 0x22ec254840507e6 0x1c3aa83930cf6))) (q (q (w 0xea6254860c84fb 0x16d431786190609 0x4bc03389cb065e 0x31c229406787c2) (w 0x3543e68193031e 0x12b419a8a30818f 0x31c23a83410812 0x1ec033889f0a3a)) (q (w 0x9b408b811d10c6 0x236435486fb104a 0x1a2c49f898f0c4a 0x17c406a83f70d2a) (w 0xf8420283f305fa 0x9f445d88490952 0x19ec1c987550752 0x2092033c0070036)))) (q (q (q (w 0x9f403387970236 0x1c00d86a5000e 0x25e42b585cc80cf 0x11142f040c78b66) (w 0x15ac520412f8292 0x9f61f085b312f2 0x219a182c47f04ed 0x111446e8707018e)) (q (w 0x232c19f86990d3e 0x1d62063c10d060a 0x31c1c9c73f0f5a 0x6c33d80670c02) (w 0xc1630083048753 0xcfc06a83d3025d 0x24fc35144539242 0x2384354853f0a72))) (q (q (w 0x39c09783d3095a 0x9f4256412f81aa 0x1a2c49f88f10d52 0x4ba13ec3e107ee) (w 0x36c1f08605023a 0x4be22985b304fa 0x180400d830504ee 0xea41c9867b00ce)) (q (w 0x19c300867b0036 0xbc44ad4305800a 0xea634d87568727 0x9f2182c067060a) (w 0x68c59c427d88fe 0x38413e8a3888a7 0x27b40cf89f68977 0xc1425d86108a6b))))))))) (q (q (q (q (q (q (q (q (w 0x19c33d801b0c02 0xbfe17f8a1e80cf 0xc164128a690f2d 0x12b22a1c7ad1049) (w 0x22f22f0c3f71282 0x6844a245438a86 0x1cb43bb83d30c4b 0x12fc3ed8267059a)) (q (w 0xc52166c7cd12ee 0x99c05e86d10496 0xf241e9872d124e 0x46c5b2833f0eee) (w 0x209416687970902 0x218c03d89170a86 0x19c00d83e10eaa 0x92e00388bb0f9a))) (q (q (w 0x6a166c0070d49 0xb34125433f8d4a 0x146c2d7424b8036 0x150e0038916859b) (w 0x13ca317c7d30b5d 0x19ee4f684f3858a 0x1a6e2228a0710b9 0x1a6e34d8a070e9d)) (q (w 0x219a13dc55104f5 0x19ec3b3827b0f32 0xf8422287af1446 0x1d62360c69b098a) (w 0x1d1428f827b019e 0x6c2a1869b0d82 0x1d8a067c24b00ce 0xa8c40a427b8546)))) (q (q (q (w 0x1a6c21f835c8d37 0x6c06786c18496 0x12ee2f184ba8d93 0x1c643c2882f0ec5) (w 0x1e9c22985870cf6 0x24fc35482a313f6 0x33c07086c907ee 0x19c00d83e1098a)) (q (w 0x19ee222885a819f 0x1d32364c7ad0e7d 0x11143ac46d58cf6 0x31c09746f990ce) (w 0x6c364847f0bc6 0x31e2a180050496 0x146c2d7859d0df1 0x92c03380c70daa))) (q (q (w 0x10fc40a40c7819e 0x31a097c81b019f 0x1ca22a1c01b0d82 0xa8c360c4490a3e) (w 0x4dc2a184a90976 0x6c20283f3018e 0x92a033c24b00ce 0x1842063c0670752)) (q (w 0x19e00d80c700ce 0x31e1a7834b098d 0x224c125c60900cd 0x12a422344c7800e) (w 0x131e20283f3098e 0xf4c39682671571 0x150e09084ad0792 0x75c238851708bd))))) (q (q (q (q (w 0x155c2ac88a90afa 0x256c2f48a9d0542 0x1e5c1788ab105d6 0x1c1c4f687770a86) (w 0x28ac49f86bb0d4e 0x1a8434c88d90d3e 0x21241f0810d1196 0x9b423f807b000e)) (q (w 0x11fc490445f8036 0x11fc14c81aa88e3 0xf4c2bc41ab88e2 0x99c361872d0d9a) (w 0xa7c1868a8704a6 0x154423881ab05ce 0x3ac42584ff1152 0x6c13c82df041e))) (q (q (w 0x117c262800700ce 0x1c740ff41ab81aa 0x69c3a9814b045e 0xf243968267017e) (w 0x1aa425784ad0342 0x27b4345893f0d86 0xfcc2f881ab0eee 0x19c00d83e1080a)) (q (w 0x117c23f807b0f9a 0x17c214cc0071126 0x1e5c3fb87770356 0x11fc412845f0532) (w 0x10141f9824b1126 0x6ae00d800707c2 0xc9418485d90fb5 0x15941ee81fd00a2)))) (q (q (q (w 0x153c0eb88a90b62 0x2ac4150895b0bd2 0x2094371826d05e2 0x1ddc16f85430f2e) (w 0x24fc353870713da 0x1a6446c869f1456 0x101408688cb0d42 0x147403d87cd07c2)) (q (w 0x1c304889308fe 0x17c4107871a80a3 0x119404a817a8497 0x62c1e284a506fe) (w 0x99c184823f0c5a 0x83c16f896304c2 0x5ec116879682f7 0xfcc12585f101aa))) (q (q (w 0x11fc2f187cd080a 0x1d4c4b1423f9126 0xf243968267034e 0x1aa425784ad0342) (w 0x27b43fb893f0f2e 0x144412823f0eee 0x1474304889308fe 0x6c1f081ab113e)) (q (w 0x1ec00387cd00ce 0xcb419780c680a3 0x12f41f0838b0f02 0x1442e5893a818f) (w 0x1f2028c00700ce 0x144263407d8a3a 0x15ea028c0070eaa 0x11fc44941a7941e)))))) (q (q (q (q (q (w 0x6ae2e5893b0c12 0x14214cc6410c51 0x1e5a028c007067e 0x99c25f872d16a2) (w 0x27b43bb88f705be 0x1a6446c893f0d4e 0xcbe3e683e11196 0x17c410784ff0e35)) (q (w 0x1e5c08d832e841f 0x22f425f847f067f 0xe2e3e6879905be 0x186c3cb84810459) (w 0x20941c5877701ca 0x1f34033801b0d72 0x7fa028c051000e 0x181c028422d80f2))) (q (q (w 0x111439f406780ce 0x111442e438b902a 0x219a22fc74f078b 0x27b43b387990726) (w 0x1a6434f893f0e0e 0x1e2c08d84810816 0xf8422287af0c36 0x46c4dc8ab08727)) (q (w 0x136c39a44a588fe 0x1ce416f8551094a 0x1b0c47883aa898f 0x25fc4f689210d16) (w 0xf8450484c70e66 0xeae23f858b04f2 0x16e42dd839b018d 0xd2c08b86c30dae)))) (q (q (q (w 0x27b449189210d16 0x9e41f0873312fe 0x11fc00d826d000a 0x185c39a40c7897a) (w 0x152c2a88261094a 0xb7c2ee85db08d6 0x16241d586d5018e 0x147c05b85af0eb2)) (q (w 0x117c1c987390e8a 0x19c503801b07c2 0x16a448b40b78716 0x122418840b7816e) (w 0xf8429a40c78c2e 0x1e9c06343ab88fe 0xb7c49081110f0a 0x11fc07083ab0ec6))) (q (q (w 0xa8c36083ab8546 0x12a409b840507e6 0x6c15180b68913 0x2dc00d8489025e) (w 0x25ec26340b780ce 0x1d344a185af0b12 0x5a2263c2df0b52 0x11143ef40b7816e)) (q (w 0xe961d282f689b7 0x11641fc45358bea 0x13ec48f846d070a 0xf0c4be43f98b7a) (w 0x271a1e1c5bd0be6 0x164c2d785db0a32 0x23ec149828f12ba 0x159639e874505b2))))) (q (q (q (q (w 0x181c2bdc2d91475 0x176628c84488b77 0x8ac28987b507f1 0x17642d743f98892) (w 0xfe42a545d98c0e 0xfe627d89550bb2 0x232c34f870715bd 0x281c0b444fb88fe)) (q (w 0x2dc222885e8a97 0x1d4424487ea8bb3 0x122605b86070bb2 0x201c16c83f90b5d) (w 0x176427d88b70912 0x2dc303840507e6 0x45441043f98952 0x2dc42f84450ea2))) (q (q (w 0xb340b443f987f2 0x223c21f885e8913 0xfe605b83f909f7 0x102c272829f0bd9) (w 0x176634c86c50e06 0x201c16c89c312b9 0x11fc2ec893f0276 0x14ac294852d07c2)) (q (w 0x167c452859d116e 0x2dc1fc84fb1042 0x4ee1a38372816f 0xfe605b8503146d) (w 0x1cea27dc59f08bd 0x141427d44db89b6 0x1c2a2ecc3f9016e 0x17760d0831504ce)))) (q (q (q (w 0x2c2c4f680d50ac9 0x177425786a9127e 0x1ccc5b287350ba6 0x1d3423f8a09098e) (w 0xf8439c873f0eb2 0x131e303859d0b16 0x16a41c5839312c1 0x131c222867b01b2)) (q (w 0x140c1f984fb09b6 0x176430383f9016e 0x201206cc5a9122e 0x167c40f82a30b76) (w 0xe2e26280d907f2 0xe4e2ce83ab1471 0x2de05b85050715 0xa8c3ec8393025d))) (q (q (w 0xe2e1fc80d90c0e 0xe4e303857b1005 0x31e49080c71421 0x31c16f897f07ed) (w 0x129434c8783127e 0x10fc400847f1196 0x1e8c40787dd0ff6 0x4dc2cf859d07c2)) (q (w 0x25aa063c1150c0e 0xe4c06383ab85b2 0x2072063c58d02d2 0x31c3ec87f50756) (w 0x163406c80b70716 0x29c10a40b787f2 0xbc2eb817c814f 0x29ca063c4d909aa))))))) (q (q (q (q (q (q (w 0x1c442140d981ee 0xf2c2ac864e80e3 0xbac54e85eb065a 0x1a9c38383f5095a) (w 0x1a6446c869f127e 0x15642ab829c8717 0xa7617585eb0bd2 0x31e19c80f5018d)) (q (w 0x1fba175cb651049 0x2dc003839380a2 0xfe61e584ac8757 0xa542b684cd06a5) (w 0x136214ac4ad079a 0xcfa0e8c4d503a2 0x2dc3e687ef0c36 0xcfe05b882508fe))) (q (q (w 0x83c086833d0a85 0x83e254840507e6 0x236447886a90529 0x2484345893f007e) (w 0xf8407289ed1246 0x204112429588fe 0xa0413f85690ade 0xbc4252838b02ee)) (q (w 0x4d43cb80eb019a 0x248441283e1041e 0x92c08688cb0d3e 0x9e426284ff0952) (w 0x11fc1f984050fde 0x22a414a877705be 0x2dc3f7408190c6 0x1a9c2b684ac841f)))) (q (q (q (w 0x232c3cb88d9094a 0x8fc063810d1416 0x11fc254850307c2 0x218c412820f00f6) (w 0x1d54040889f0982 0xa543bb82df1152 0x2dc00283ab067e 0x213c3f74081922e)) (q (w 0x2dc3e68081117a 0x186c17587968103 0x3643bb83e10fde 0x119c3f740c78f9a) (w 0x1d543e680c71126 0xce40e784d8818f 0x12b42b685e4841f 0x236434f86a70e0e))) (q (q (w 0x3b422a884a844b 0x43449c424b81f6 0xaec44f824b0be2 0x31c30485ff0fde) (w 0x172c20283f310c6 0x22a43e683ab0a06 0x2dc3aa80811016 0x1caa063c9330103)) (q (w 0xf4c0cd86ff138a 0x1e1417382670e32 0x10141f98311062e 0x140c4c9861b0952) (w 0x92c03d88148497 0xa941f84281854a 0xcf6152881485d7 0x5a405b828105d5))))) (q (q (q (q (w 0xa061d58081018e 0xcfe4c987db03f9 0x11c19f807b0679 0x5a414082dd059e) (w 0x31c04083ab0a06 0xe2e152881e8503 0x742140c0810502 0x5400c800f0646)) (q (w 0xe944be83c308b2 0x247c4aa83a10f3e 0x2cb426087f30b46 0x158449841d18a06) (w 0x1e7c1d2875307e3 0x7460e88b2d0fe6 0x20b2263c50b1115 0x116427844cd909e))) (q (q (w 0x168c1d2891f12fa 0x186c20284a90556 0xaac42789508557 0x1ec4c942ab899a) (w 0x158427c44598f5e 0x1ec26088670b46 0xac0fc81fd03aa 0xb3c3a987db008e)) (q (w 0x74422c82ab05ba 0x1fa2015c2790a06 0xac45687c3109e 0x2041d580c70502) (w 0x31e5b287f48057 0x1c5c0cd82470fe9 0x31c3b041d584ce 0x1e0c1f081d511ee)))) (q (q (q (w 0x110440041d58c36 0x186c3c1849103aa 0x7e20eac73d0ff6 0x71c50487db008e) (w 0x2072123c4c10bf2 0x142c3c9876f16ca 0x364263828187c2 0x91c4c584670c36)) (q (w 0x1ce20eac50303aa 0x75404042ab88b2 0x140c0b482ab0056 0xa0444641d58756) (w 0x1fa4233861b0576 0x1f0c42e880501b2 0x2041d581d50e9e 0x1bbc3f940d98056))) (q (q (w 0xb640e88afb165a 0x203a0e8c7e903a2 0x124c41641d5909e 0x75628181d5048e) (w 0x201415d850b1131 0x74415581d510ba 0x172c01580d90626 0xae04083ab0a06)) (q (w 0x23e206cc38b1009 0x2020e8c3390392 0x2044c5824712be 0xeac28181690556) (w 0xa06152883083ab 0x2ca20bdc12502f5 0x1c6402a819b021a 0x96c3c28567078e)))))) (q (q (q (q (q (w 0x267c0bd83dd04ce 0x1824202835b03c6 0xd82233c07b0bfe 0x232c0bc86990bae) (w 0x3ac2f8810d019a 0x3ae1f0840507e6 0x3ac0e884670d95 0x130430483e108fe)) (q (w 0x206c14a876306c3 0xcf42818609054a 0x1292140c0b70502 0x5ec1ee87830a9e) (w 0x3ac376835b03c6 0x17fc1f0840506c2 0x200423f84c100f6 0x2c2a075c1d10c12))) (q (q (w 0x1c5c0d08b29138a 0x10141f9896304ce 0x1e0a0bdc80107c2 0x3ac3b0817b018e) (w 0x204c400807b08fe 0x2dc1f082810ff6 0x17fc1c686090a06 0x3b42858684818f)) (q (w 0x140c019828f08aa 0x11c19f40eb906a 0x268c075827102f7 0x31c123883500f6) (w 0x20400283f303aa 0x5a4155802b0bfe 0x362063c3ab0a06 0x142c03d889903ba)))) (q (q (q (w 0x140c155874f10ba 0x1ccc14a873c81b3 0x3ae00287590e96 0x219c3fd82950ecd) (w 0x7f4075807b10b2 0xb3c16f82d9008e 0x36406382dd0616 0xeac281800502d2)) (q (w 0xac2ff86090102 0xbac152824a8057 0x213c12388b7100e 0x1fac03d850b1136) (w 0x140c45287510f8e 0x217c05b88af000e 0xd843b940818056 0x19fc40389ed04da))) (q (q (w 0x226c3818247127e 0x142c23f8adf0fd6 0x18242ff888f116e 0x14b43e383e10102) (w 0x140c45287510a56 0x217c05b88af000e 0x1ec0bd40818056 0xb7416787eb018f)) (q (w 0x22943a8885f0102 0xac45780070a06 0x22bc1c9402b816e 0x124419789168103) (w 0x186c3cb811b1016 0x249c45e40d98f9a 0xaec41287cd01b2 0x2043f78505113e))))) (q (q (q (q (w 0x218c3e687550056 0x23c429940d9816e 0x18943bb40eb8d86 0x1854205810d047e) (w 0x258c133872d07a6 0x1f341f084a50f2e 0x202c41286091126 0x1fbc44f807b0576)) (q (w 0x154404085030a0a 0x218c06c893b0356 0x2dc2e587550f9a 0x142400340d98056) (w 0x36601580d902f7 0xcfa040c0b70101 0x1fbc3ed807b048a 0x140c43187cd0eaa))) (q (q (w 0x1f343a982cf0102 0x51a040c0b701b2 0x1aa439684ad00ee 0x1e5c585893f0342) (w 0xc2c44987f713da 0x39404086090356 0x218c3bb880b0ea6 0x2dc1f087550f9a)) (q (w 0x20606c82d905be 0x20206cc4590f3d 0x1a92015c02b02f6 0x24e2040c02b016e) (w 0x2dc01585cb022a 0x2dc4128301113e 0x218c040880b0fde 0xbdc1f84081816e)))) (q (q (q (w 0x202a0a3c75305ba 0xac04082d90d4a 0xaa43bf4081816e 0x3c00a8686816f) (w 0xaa43fa41ab8032 0x230c123883083a3 0x1c05b87d90a06 0x20415387a7054e)) (q (w 0x142444c402b8056 0x2de0e3844a8103 0x1f9a0eac2a71039 0x11740b2423f91aa) (w 0xc6018839e848b 0x2a2a125c31f07c5 0xc6c338426d8a12 0x3a600280e88503))) (q (q (w 0x4c214ac31d0765 0x22c4276413185c2 0xe603980388577 0x2d42063c517018d) (w 0x2bec24a42dd890e 0xb8618d867285bf 0x14ea175c31d06a5 0x4405443018c06)) (q (w 0xc7629384628153 0x1d6a123c511048d 0xba4137431f87ce 0x8fe282823e84df) (w 0x1ac2125c24b0d45 0x8c4595432f85ca 0x177c2cc840309a6 0xa4c234828f0b26)))))))) (q (q (q (q (q (q (w 0x2a219fc2e5020a 0x44429240a9870a 0xd86285866686a7 0xe4e2ed86d3062d) (w 0xa562ab85510529 0xafa1cfcab512a9 0x7944f2415d82ba 0xb4c10841e586b6)) (q (w 0xb4e51a87448423 0x1fea1d5c0e50ec5 0xb7a1d9c76701ca 0x141c3a743e38f2a) (w 0x142c04043e78e9a 0xfc6285876e8103 0x132201c5091009 0x142442e404d824a))) (q (q (w 0x11560a3891e8897 0x5f20b1c3b102c5 0x26d2044c0890206 0x2092081c4c10a1e) (w 0x1cfc0e8816902d6 0x187a1d8c2a703a3 0xa8c0e840f181e2 0x11640b5880a88b3)) (q (w 0x1d521d8c1690762 0x7441d8873d054a 0x7440b5873a83a3 0xf417541d18762) (w 0xec608a86f2807b 0x11661bd837f094d 0x205a1f4c3e91255 0x840df4463854a)))) (q (q (q (w 0x124e155879e88cf 0xa3224ac2a70625 0x45439a44a78382 0xa8c3ac44cd8236) (w 0x13564df880089a7 0x12d60d881b50969 0x1cca24ec2d90939 0x136e2578587032a)) (q (w 0x13b639981a10e15 0x2402278cafb0f45 0x246a27dc5530696 0x5a4254802b02b6) (w 0x56c3fd4507854a 0x141c01589588a4b 0x149621d85248a0f 0x2052293c4a9054a))) (q (q (w 0x45c065452b8876 0x172c15284948197 0x12ba08bc5e30a0e 0x11fc24ac6e90d5e) (w 0x45c28387590b56 0x3ac4e0452d854e 0x75c0f183c90e9e 0x18404f81f7017a)) (q (w 0x70408380f30db6 0xc3417c85d307c6 0x13b40ca82670e6a 0x1cf416c833f0e66) (w 0x1ce43ac847f054a 0x14b408b850702d2 0x141c39f4061854e 0x1fd415480eb80c2))))) (q (q (q (q (w 0x127451d411780c2 0x17fc16c8aa912fa 0x26d21f1c4751052 0x12041f145078a3a) (w 0x18408b8b1b08fe 0x7c268411782d2 0x106c0a5401d803a 0x22407882670d96)) (q (w 0x13d43c2871908d2 0x1840b487a70ec6 0x45c0d18199033e 0x186284801f81d6) (w 0x5a2044c1d10e9d 0x184044852b0a4e 0x7c154840280c3 0x186030813703a2))) (q (q (w 0x141a044c15b0e9d 0x3ae0e382d914ee 0x56c39c82471315 0x112a044c5090112) (w 0x222075c08101d6 0x12a40b4801f054e 0x40c3d782468113 0x20c2075c0eb038e)) (q (w 0x7c0b480eb0112 0x14243a7401f80c2 0x1352044c2a700c3 0x7c3a5801f02b6) (w 0x3c621b80eb82d2 0x3c408bc4330e89 0xa9c40d40eb81d6 0x7e00f80eb01e3)))) (q (q (q (w 0x20520e8c4b50f45 0x10cc00f4247854e 0x13a200fc0eb048e 0x3ae361865f053e) (w 0x1b7214fc2670619 0x266c14e43e380ca 0xbbc0ec8662853b 0x16242c68a668837)) (q (w 0xac18288ba88d3 0x12d611c89f0860b 0x13463fe802b0ffd 0x1a2226ac01f0fc1) (w 0xdda274c01f0056 0x1b6a1bbcaeb0056 0x5a227ac6cb054e 0x7dc0b445078a3a))) (q (q (w 0x149e03481688a3b 0x14b624185570bd5 0x201c3ff801b01f1 0x170416781588a67) (w 0x73c53e83b4859f 0xb5416584ea876b 0x205a29dc169097e 0x13622a1c8190056)) (q (w 0x16d418e45538a1a 0x159656685d10ab3 0x26ba2acc5b70ab1 0x1bc1f1402d805a) (w 0xac00f886a87c7 0x15ee15e82de8adf 0x16263ff801f09a1 0x4c00680170d05)))))) (q (q (q (q (q (w 0x16ee28b81688b1b 0x1e8c0d881b50309 0x36628180d88baf 0x16941e083c706e1) (w 0x10c43e643718326 0x5c35b8739054a 0x1f321e0c00d0026 0xf1e39c82a5087a)) (q (w 0x1a1c155c51f0555 0x1634009800d002e 0x1c28184928bb3 0x124c2ec87cc8927) (w 0xf061e083c70f66 0x1ebc155c2ab0d05 0x3400b82aa878f 0xf0436542ab8026))) (q (q (w 0xf06009800d002e 0x13c41fb82c114bd 0x22c437080d5127e 0x1ce40c287b30b56) (w 0x1f440da81b10f46 0x3661e0873901b2 0x74406c83c70f99 0x4c00680170782)) (q (w 0x61648e894a81b3 0x15340db81b10779 0x14e40d341b589ae 0x6c410281b4834f) (w 0x195c12c41b5836e 0x196412c41d18402 0x9661748ae4840b 0xd421dec2a70d95)))) (q (q (q (w 0x10427143c195d2 0xa9c10f404189ca 0x5c006884b01b2 0x14640da421f8026) (w 0xf1e2be8840836b 0x1ecc015842d0d6d 0x4c0068017136a 0x124e28c81b70362)) (q (w 0x6c271c2a30d95 0x10e43db87b30b1a 0x4c0068017085a 0x1ebc10f82ab0f8e) (w 0x6d624981b48557 0x167c27e83691325 0x1a1428287c30f3e 0x87c1558503036a))) (q (q (w 0x4c00680170f5e 0x15d2006c1b70366 0x14142a885b30d9e 0x297c4cb40138a72) (w 0x6ce5508b04802f 0x159a0dac42f0d0d 0x6de27e84f70492 0xa9c3a1842d0d0d)) (q (w 0xe0c0da86db0d96 0x6d6006838906fa 0x292c10fc66f0081 0xc4437a83168493) (w 0x142c33087a48557 0x15fc4e543698a06 0xc5437283108927 0x144c58444e58bee))))) (q (q (q (w 0x15d628c866089e3 0xfdc52083c70d21 0x10ec4d4884a878f 0xe0c1c481ab0872) (w 0x1422c6c00d06fa 0x19f4194884b06d2 0xddc3448aeb0646 0xe0c1be8389036a)) (q (w 0xbf414f4051801a 0x111427186da8bb3 0x163434181ab00a2 0x341c1837d0712) (w 0x27bc30081b680a3 0x1a1428286d90b3e 0x1a241bb801b0aea 0x19f4194851f0872))) (w 0x6d457583250646 0xdf41c183890356 0xdbc051001a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,66527433515093),(6,163),(7,119860593524869),(9,4686036001307274739760),(10,119860593524871),(11,4612231011162609123348),(12,119860593524883),(13,6235476935654773530676),(14,13134568226422339477509),(15,139102516093015),(20,103366240837765),(21,16979255381),(22,76171071437359853291774085),(24,108313439338637),(25,103366241173637),(26,70126147164364328548991125),(27,15089819494550180372486),(28,9298190447976543060101),(30,32040297760945562395926537),(32,886463599641382996314285588558),(35,1040433780048076967),(38,6641544022998964535348),(40,80273342496821),(48,1035911485299957784),(51,9482387620504831451221),(53,8560081976655388745861),(54,7674750854955835465861),(56,905309847033135237),(62,9408879935013365555335),(63,9187550532977523703905),(64,126459139006569),(68,1035911485299957815),(78,1585320401456799761),(83,6862963503626974257287),(84,8191286701271551254663),(85,990891434361176217),(86,13134550210374361653293),(87,4219248806174810695723536633364614),(89,76775866388575340004229286),(91,70126147101307335890870441),(92,8560320667435773526149),(96,193520556285969),(97,1720444882952626235),(98,1040442026183917703),(99,8523301087845039808665),(101,14647106643980540108804),(103,16711950390),(104,623991905946996022877976330372),(105,968373436022988947),(107,15089819494548301324294),(108,1335320),(113,1715941285405974590),(116,15717068780757343856017412),(117,1022571721747150195295640870967),(120,123153423269913),(124,689132662241525788),(126,74357129229057803179778183),(129,1040457422299799716),(139,123709353558040),(143,8560329705974398263431),(149,968373436358566035),(151,16710893622),(152,77075699505508196780597405),(153,1153018273174143135),(157,4706083592785844875715963922743428),(158,1531279404348096589),(163,1148557008704086178),(165,846773498512949407),(170,1139531116677685405),(171,75564874335441879278264467),(172,75564874335441879278280851),(173,1008923426667438233),(174,75565944255605904046964895),(177,2251609936497299083896645445173292),(180,168),(181,139104932913321),(189,66527366406229),(192,23690420325),(194,4686036011203483730014),(198,810731501515096085),(211,15680295469787923480624),(212,761192459732680839),(213,119860593524936),(214,4686036001307274756144),(215,846776246755074181),(217,123323420585954958589034527),(218,118207298977924),(219,1121489225746792580),(222,1315079681447600132),(223,1315106069726666756),(232,3910970979345934680080),(233,1026915284316102788),(234,125352446558233),(238,8449514108801221148808),(242,9187519006128850985095),(243,38388006945228844958466096),(244,126455716831366),(246,14094852773211485429791),(247,32038674276312695781498884),(250,1139510222534189209),(256,1769972931565568044),(258,1841999188716781584),(260,562167574183426718256319061290772257718327),(261,623997043881729379004184961193),(263,8560320698774204096645),(264,1139536062601142440),(265,135802303979684),(266,102266259734690),(271,983032594112199574789814927438),(273,6678482552090996744340),(274,12655038458794684981342),(275,574473093641759578005508784260),(278,8560194570494699405457),(281,574473397570472579475550011524),(282,67705712652168438530211936),(284,10201538613),(286,126941269622481847775969294),(287,4058770141607484588068),(288,77380661420849021262217422),(290,1004404982089474194),(291,13422764057),(292,487302628465918862921509111511357606953026),(293,56494340003890612084253989675800248324),(294,761195758468890759),(295,16040902799),(300,1720444884026351671),(306,4686022487209387999264),(308,16711483478),(309,1855542427017584676),(310,13577375661930608123952),(311,4685968444562810036279),(315,139654688088190),(317,85765463965721),(318,4686035998007800537108),(320,3689691126247949647876),(321,123707138973748),(323,4612172463818771234852),(330,4685972933314735030276),(332,2400521),(333,139103321890985),(334,520010609877134895316269239687404719472671),(335,104466222489745),(341,140750106345637),(343,114852565035825549130694684),(344,761192459732680849),(345,711654512695975969),(346,113260906021007),(347,1711437685778194461),(348,136905708339425),(349,815247201408360596),(350,103915996954786),(356,32038784983802034472189980),(358,1153058410315161769),(359,9334908288042517389459),(361,900805697582309397),(366,1585336894332592145),(367,846776247426293908),(368,32040223973969267557703684),(369,1153060604975915181),(373,32040297760945562395926534),(379,140200551743650),(383,9408839379524156366998),(384,9408852890874270728340),(386,9150296699128104280149),(393,684616420914790424),(396,8560320698775009263765),(398,37782953658532082238308398),(399,3579078225700204052500),(400,74357461301979076927676551),(401,887298196832829572),(403,1711437685778645052),(404,124804368744580),(407,139100368904339),(408,1747442840008957956),(409,1459221259950268420),(414,13422764085),(415,139102516584605),(416,9408956492908697215096),(417,74659729681894429093699748),(418,1026937276696404100),(419,1026937276964839556),(424,1468220762757849094),(425,436896998113927193),(426,9408884439714182586569),(430,123151745196057),(431,17181311037),(432,815232904804114533),(433,1035941177416278150),(436,623990092152348154921472696425),(440,77077212323189069018554518),(443,9335034403677772824780),(444,15053020595190753755202),(446,923326993851793540),(448,4686036001307274756156),(449,932334193106534532),(451,186922815889476),(452,986377388634980484),(453,126451958202421),(454,139650057355385),(457,9445872513899271127228),(458,15495751454661412421644),(461,13208337187768711438383),(463,9445881522749269713084),(466,1148557008569884834),(468,138555176222744),(469,702608274738290709),(470,13208337187768711651407),(472,86867257270295),(473,900818891990278165),(474,8560320691626036068485),(476,139654017458350),(478,657599221734514713),(479,9150287705672744869909),(480,262470492332633250670230126598),(481,9445881522749001294014),(482,136904633950310),(483,309517654655852341341196681236),(487,1585320400316006417),(493,123159329702032),(494,1071984270166769830),(497,8264902537481343279200),(499,8486529178192438960152),(500,1540282755446136851),(501,38387896242242555669512224),(502,1116994974048518160),(504,1026906485068472348),(508,193520556818511),(509,7707625167042290613441295746039828),(510,1531279404347629573),(512,140204444541097),(513,1035926878462746676),(520,38387896242240905932324934),(522,8412706189046654935193),(524,14093884496543895789647),(525,314473646274736963223181254703),(549,126457259958377),(553,193520556253201),(554,1148557008704340130),(556,1008928926440464542),(559,136904633532440),(561,116556353404981),(563,1315106069726666765),(564,9113547359708362563741),(567,1135030266232471708),(568,4685909891720541290516),(569,1121526065091354820),(580,140754200477925),(585,208915598712915),(586,207264452165664),(589,4686035998008270110752),(590,1139546510780178601),(594,38387453493357690512400415),(595,846776247694762153),(597,98966314942516),(602,12080840825),(603,12618009843415648755743),(604,1720444885033345118),(605,38388006895679902000259097),(607,1153024870042583199),(609,15436906723),(611,1026943868463816800),(612,13134550210374361784388),(614,711652309847171095),(615,8560081976655523029127),(616,1139528367697461300),(617,1143997876691984437),(618,1139503072822354004),(621,106391228194838840737456159),(626,9445881521647878914210),(627,257522661627167870579594543126),(628,9334710100518767632471),(629,9445570729839324053663),(630,5756068777312087449624),(631,619042261483807790925434208406),(632,616568497025439362677814395014),(633,1535796199658266653),(634,684627416702812281),(637,13208337187768913027151),(639,8523422693281852891271),(640,7674750854955567030414),(643,15638241481),(654,96768164659336),(658,1008923425862000692),(659,13490004103),(661,14295441462),(662,1720444883154100286),(663,1711436585125765149),(664,74961075454353280875823120),(665,529892744711714045547099095068),(666,633902378470293669817414828194),(669,140749636386975),(673,139102583947318),(676,138554371768492),(677,17181909223),(678,138554371571884),(681,9187519006130528878756),(684,4612240021110173220910),(690,940872212810493491212571754525),(691,139654017433774),(695,1139533859148005463),(701,815247201408401556),(707,1585320400987086873),(708,1139528365549494324),(712,574473397570256378651057537109),(733,15638257865),(735,1585336894333083680),(740,113260906135695),(745,105014904504479),(747,117108928356404),(748,1148521270415188113),(752,3579091735399373602836),(760,614085967227608355171441229972),(764,125906632220841),(766,1117003217701371920),(770,16711360566),(775,1751936540138848260),(776,138546787033113),(777,1751958533056086060),(779,1153018272503029917),(780,1842008532686258180),(781,1153060604170485919),(782,1157562008867946598),(784,208915733127269),(785,136901278507060),(787,1148555360644874430),(789,3350797),(791,1153058409374793830),(792,12618144956902162473030),(793,25692699076967891776733192),(794,3547417),(796,3547421),(797,3547423),(798,3350817),(801,3252517),(802,3350821),(803,886471457437845056170932953120),(804,14352044320389790793794),(805,14499618272979467206722),(806,1783483730447679532),(807,262470492037476332793191841836),(808,1842030525603495980),(809,14794766178158820032578),(810,14942340130748496445506),(813,1391681010038964244),(814,841831266974903526344485814276),(818,1153025970359517329),(820,1878069771070382116),(822,1585320401456832529),(823,3252551),(828,815235655193903188),(830,80273342496875),(832,810695765172363287),(833,92368775725188),(836,954843394345042004),(838,17114800360),(839,1878069769795043388),(841,4612176960270029594628),(843,103366241058837),(845,13422207001),(846,1657421977034227792),(855,3514721),(856,103366241001619),(858,136349643374645),(859,963850593599782998),(861,3416421),(862,3449189),(863,3481957),(865,3383655),(867,3449191),(872,103915527094429),(874,136904499298328),(886,810728206269186100),(890,105015844151461),(892,139654687866904),(896,702645110458204181),(904,13208413748962578186278),(923,13208413752811003355174),(928,1612358492500041798),(937,139100905914530),(942,41408845637606343165788180),(943,15237573608719084118071),(946,25233924197),(958,14093884498193163231319),(964,689133764974657566),(972,1153061703682113693),(974,9150490364358582894712),(976,1153061704957182097),(980,1540285504695230486),(981,1031427681311695017),(984,563016480653590596),(988,3579051200253008257049),(990,38386973864499874327928857),(991,15385147574503101579341),(992,1144031963700273247),(994,4464580493530640916497),(996,1031423831812767891),(997,7221384602531700378310817012285462),(999,8818336396986193051784),(1005,102266461036706),(1011,1603340847884836900),(1014,102266460979345),(1020,138550545711225),(1028,1153021021282099345),(1033,1026919679208005684),(1041,855787295776981137),(1048,125352446599222),(1050,125357748330601),(1051,56826191981916165036359704),(1052,1135032458745421929),(1053,4686036004055785652256),(1054,1153061706769121439),(1055,71939646596761015184359593),(1058,860283745827127432),(1059,436899197472735254),(1061,1116972980930379896),(1062,4686036005155297280032),(1063,140204712468642),(1064,13909417055807135875151),(1065,114861087508179586827198532),(1072,124826092322162295106363431),(1081,6494042136800291659911),(1089,1148522921024987298),(1096,623991905946860888497117528197),(1102,126037195082781245896982629),(1107,1153061704487477410),(1116,139646433435673),(1120,12618036870511105556559),(1121,126451958226998),(1122,846776247090651269),(1124,14093884498192558907423),(1125,1540282755446382614),(1126,779213455781740692),(1127,1878069770868924493),(1128,1720444882952806462),(1131,99517748977817),(1132,3383639),(1133,1531271707766267929),(1134,3416445),(1135,3121505),(1137,4612235516962065334304),(1138,37783433323428041827393568),(1139,131401304367238),(1140,1071984270166614182),(1141,1720444885033345086),(1142,186922815889428),(1143,15385147566807795408932),(1144,3383679),(1145,3137917),(1146,4686035992508430213151),(1150,4612235518062315241552),(1151,126035128867289459990110229),(1153,1121506820214128692),(1154,98964100251700),(1155,136903425990740),(1156,16711360596),(1157,10268639316),(1158,136899398893592),(1159,8053751832),(1160,16711360608),(1161,136354542592120),(1162,10268639328),(1163,8053850136),(1164,905322491416313908),(1165,98966314844212),(1168,423386199433068564),(1170,140204712886453),(1172,3137889),(1175,8781695141207319584934),(1178,10268442710),(1179,123709420675158),(1181,141295700902008),(1182,2941271),(1183,3416405),(1184,2892117),(1186,29319661241973535297241117),(1187,3579091736498885148704),(1188,1589840494832894014),(1189,1720444885033402462),(1190,3449173),(1191,115465033918161135642271766),(1193,79171347423286),(1197,1720444883556876350),(1198,135802303979668),(1202,900804048113532980),(1203,38387896264764402701156432),(1204,9150274193224595308596),(1206,103366240968851),(1207,117110606307475),(1208,84122572750871),(1210,1585336894333050960),(1211,140754602557599),(1212,14093884498193632993367),(1216,110511187230806),(1217,10268639318),(1219,8191210140077483270291),(1221,1026904286045216792),(1222,138554371571901),(1223,3514709),(1224,45944494352641873015996440),(1226,3449209),(1228,614085967227608346375146864785),(1230,1134990677303566391),(1231,1040442026653720711),(1232,138548666663033),(1233,1044934630963486856),(1234,1148541612185690274),(1235,12617964804669589348377),(1237,64685205987628932890542096),(1238,12617900199),(1240,1531270607113789465),(1241,1040457421158785193),(1243,3449175),(1246,9445881522749001547998),(1247,123153423269941),(1249,186926976639058),(1251,130307430523045),(1252,1720444884832018526),(1253,208915598884965),(1256,572025878461530172),(1257,194072191909948),(1258,4612235510913610252320),(1259,9371648634557662142485),(1260,15385147564608570400813),(1261,6678405983748827086872),(1262,1121527164602982497),(1263,210562987049040),(1264,4686035998007330529311),(1265,614066016483078868890773020701),(1267,3121509),(1268,208915733127276),(1269,1148555905367113890),(1270,1531270608053510173),(1271,140754200363239),(1272,98966248038452),(1274,4612172460518827065376),(1276,117653515968537),(1277,125352715067446),(1278,1540282755446382662),(1279,37782510954693659118010390),(1280,188572754493472),(1281,116553870123033),(1283,140754200354985),(1285,9150301217023463555192),(1287,3481969),(1290,574473397570256365456716374036),(1291,14021056788617746677780),(1293,4612235504316674703380),(1297,125357748363373),(1300,38388006841633956014825497),(1301,3547447),(1302,4058752123909030936608),(1303,3984965147614192730144),(1305,1585336894332600351),(1307,139104933036264),(1309,9445872512250003554485),(1312,4612235516961259929620),(1313,208915598770259),(1314,14021056788619290386452),(1315,1855551773201834004),(1316,109960827248721),(1317,14610298737421724516418),(1319,139104932921575),(1322,1720444882952634419),(1328,572025880273813564),(1331,75564874335441879278280861),(1332,4686035992510107934751),(1333,4686036011203080994878),(1334,1035944471051493460),(1335,1035945576267300947),(1336,9076843046387410083975),(1338,77681158607051135160295560),(1339,124807187701924),(1343,77380661420849018577494191),(1344,17180385341),(1347,13208364209916567396390),(1352,38388006850642804537008153),(1353,954848893111279751),(1356,7896021713497137275014),(1357,125355601207437),(1358,1720444883154198590),(1359,15053020599039849799746),(1362,186926976655445),(1364,105011816611870),(1365,38386973864499874327953428),(1366,8191210140077483237511),(1368,14093884489946423025695),(1372,5030552625516973389041000359534712),(1374,193520556679200),(1378,138553766912067),(1380,1711437685778587708),(1381,25502392427),(1382,208915598368797),(1384,140204713017532),(1385,1603340298196131876),(1390,13134568226422474448964),(1391,210015244607582),(1392,8781695141208057897161),(1394,1720444884026376251),(1397,981902380337037398),(1398,9408947493957323702462),(1400,4686035998008270094368),(1401,119688342092277903713206338),(1403,140754200355045),(1406,138000857333908),(1407,99516809453716),(1408,1153031467916574736),(1409,9445687828371732676624),(1410,123323420585954960199925792),(1411,208915598770267),(1413,3579091735399373209620),(1416,4686022494356415168544),(1417,7895918079571503816727),(1420,136904835915944),(1421,544992736026804256),(1422,37783433354953239218593817),(1426,1585320400517308441),(1428,3579091736498884837398),(1431,4612122919273859874848),(1432,1148557009711120574),(1433,124826276897696021939372087),(1435,15089778950056423038980),(1439,12617996332616766644255),(1440,544992736026689568),(1442,4538335942979289874454),(1448,1585320401456848913),(1453,1031427680908943508),(1457,3579060208549291597846),(1458,3579060208550902226973),(1460,981888634763567250),(1464,1787984030600568836),(1465,8707908163812835532964),(1468,139104932577468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722680 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c344843b09e9 0xc8c02883690cfa 0x6d457584e90652 0xe240d581b71096) (w 0x146006837d0706 0x1a0a0d5c59f09e1 0x15fc206405180a2 0x1b8446e8620836b)) (q (w 0x3b407d86b6836f 0x19403786b68647 0x6f414c805c864b 0x8f2001c0030002) (w 0x161450d405d8d8e 0x8f632d82850b02 0x219a142c2f5053d 0xa6643c88bd0872))) (q (q (w 0xca605f83bb0169 0x5920aec5c702b9 0x22e414c436988b6 0xb1c2a085d486fb) (w 0xc611780308707 0x21e421b815b0719 0x1fcc1be87590532 0xdf626085528533)) (q (w 0x2bc21c4c2d91319 0x2d14588438d88fe 0x4c54081ac8777 0xb9c07185ce8027) (w 0x94c18b83150582 0x4e2d985390026 0x16cc46488f31395 0x6b628f87d681c7)))) (q (q (q (w 0x1fea071c48701c5 0x20341f984d1085a 0x2bcc2dc89c888b7 0x134633b866f0c96) (w 0x92655e86470491 0x240a10fc21f0c99 0x1f9a22dc7fb08b6 0x86629e826d0432)) (q (w 0xb2035c26700d5 0x72426b84d9073a 0x16cc4ef89c8805b 0x14e42828adc84db) (w 0x11c409f8b2889c7 0x188c39e890507c2 0x202c3fd843f1002 0x202c311873d0d02))) (q (q (w 0x11c621687fe827f 0x4fe40587fb027e 0x200409f847f08e1 0x4fe40587fb087e) (w 0x18042ce81ad0b5d 0x202c09f880f0ff6 0x6b61f08352827f 0x2c2a238c9d30959)) (q (w 0x102274c8e30afe 0x13c636188f109a2 0x232c012803f01d1 0x23641fb83f50812) (w 0x12b435486a7127e 0x27c2074c3e108fe 0x14440b44409885e 0x14f601282e089eb))))) (q (q (q (q (w 0xf0e2d283a50785 0x14d62ff85a50a69 0xf0a2a9c07902d1 0x66425843c38bfe) (w 0x16fc12444b1890e 0x202c20485888493 0x246a204c5cb08b6 0x440b3810b07e6)) (q (w 0x13c03281490012 0x10bc20185328aeb 0x1940a487fb027e 0x2d92027c1e3009e) (w 0x15d4027453387c2 0x89e11381fc809f 0x6c2bac42f0ffd 0x201c3fd84031232))) (q (q (w 0xf4c0744581827e 0x47c38b880f0ffe 0x143c13384c100fa 0x160409b899f09fe) (w 0x1304288811e81d3 0x246c07487fa89ff 0x12943c140e98956 0x9342a787f51002)) (q (w 0xf7440783e10882 0xd6c03e87fd0216 0x13fc3fd87ff0876 0x4fc28182270806) (w 0x13c03280090022 0x246a027c0e902ce 0x13c40387ff0036 0x524212810a809f)))) (q (q (q (w 0x13c00480110252 0x46074816700ca 0x2e2027c9f1027d 0x15ac256407d80e6) (w 0x1d40b440b99296 0x42e05681ee81d3 0xbca09fc5a9027d 0x17a44a5823b0186)) (q (w 0x89e32a866b0b66 0x902179c1b70b55 0x176430642418b86 0x3dc3a244a5897e) (w 0x142255c7fb0ece 0x1d22077c0ef0202 0x1ffa080c7470056 0x13fe3fe880b000e))) (q (q (w 0x15ae43a802b1109 0x1a220d3c1a70dcd 0x3dc462824d0d62 0xa3c13980508b03) (w 0xbda2c2c293039e 0x54c0c8458d801a 0x129e16a84a68b7f 0xb3a1dac1070769)) (q (w 0x128c1b842cf85ea 0x128e24084da86e3 0xa72113cadf044d 0x262c003429d95a6) (w 0xb54023806089b7 0x11441b45c38bf2 0x1f6c0fc81ff0b86 0x1ce426d85f9038e)))))) (q (q (q (q (q (w 0x136e0b480070a06 0xa3401480c90779 0x11c46140298526 0x7fc022802905aa) (w 0x140c2fc87db03f2 0x340b481c7054e 0x20c40034029800e 0x12d426d8029054e)) (q (w 0x32622088348053 0x112a1dec33d0ff5 0x1f6c15e81f903c2 0xef40e385f9016e) (w 0x3240b48503001a 0x1c1f980290882 0xfdc565853c8053 0x3c02840c987ea))) (q (q (w 0x26cc0e38232801f 0x26dc20542338982 0x272458887050272 0x1c7a1dec47f0aa2) (w 0xce426c44db8342 0x7c437450f8a1e 0x99c116453d8056 0x135626a87f0845b)) (q (w 0x7e22e1c43f10c9 0x171e0e385f90fb6 0x17660fe89a3008d 0x170e2e180291175) (w 0x22ec2edc2a7104d 0x177e06a89708bbb 0x20e43e881dd0ff1 0x1c3f8886500f6)))) (q (q (q (w 0x17762ee87571176 0x4761a7811d09cd 0xea630883a90bb9 0x7842bd80d51241) (w 0x7f445085051156 0x1cbc03c826703ba 0x232c46c86a7013a 0x21942228757022a)) (q (w 0x1a3445f882708fe 0x116c2e188950fa2 0xea400d85030bba 0x22521d4c8b30fe2) (w 0x56c3f8445b886e 0x221a0adc45b0952 0x56c43b83a9085e 0x116e0ca84ae82b7))) (q (q (w 0xa1a0adc15b10c9 0xa3c14882c10372 0x11dc58242878a72 0x272c19944e7895e) (w 0x151405683268667 0x12ca193c8dd0d76 0xcc22e1c3d30336 0x2c1c54f43318c92)) (q (w 0xe8c0bb45dd8a72 0x1ea20bcc1790747 0x942088c1110922 0xe442e642518ac2) (w 0x15fc0644391895a 0x13a064cb070b9a 0x25d2248c3f31236 0x1bc435389e90ae2))))) (q (q (q (q (w 0x203424887fd000e 0x4fc40588010812 0x1fd41f0847f1666 0x200424887fd0b66) (w 0x12d2204c409101a 0x1ffc09f880b085e 0xfe2204c7fb0812 0x200423e88010d4e)) (q (w 0xa06012828087f3 0x27f41fb83f5069a 0x1fec21d87fd07c2 0x12b43548181127e) (w 0xfe446c83e906ea 0x11f43fa813f1016 0x202c25a88010796 0x2a943fe434d827e))) (q (q (w 0x1f5c03d843b0292 0x35401c4375809e 0x13fc1f083f71026 0x10142c487d70ffa) (w 0x13421d813f1016 0x5221bac04f06ea 0x13602686ed130e 0x1ac15a81430325)) (q (w 0x1340e4803900fa 0x16ac40984c106aa 0xbf41ba893f0dc2 0x203c23a84810f06) (w 0x202c20285890812 0x1ec0088801027e 0x1f5c3fd8517009e 0x175416084a48023)))) (q (q (q (w 0x16ac1e985710e2e 0x1aa437086fb095a 0x1e8c1ba893f131e 0x202c2028589101a) (w 0x1fec3eb8801027e 0xf342b880c8809b 0x24fc46e86a7095a 0x1ff459f869911b2)) (q (w 0x20343fa850b0876 0x4fc40584050b12 0x1fec027834d1002 0x46008804d0f06) (w 0x44026c43b09fd 0x1fec027813f080a 0x44201804c8023 0x202c202804f0ff6))) (q (q (w 0x12d43fd8575027e 0xdc2008c13f1016 0x42026c12705fa 0x4fc40584b50506) (w 0x13e1c282408023 0x15cc2bc821d03a1 0x1e3c3e0845a80d7 0x266407686b680fb)) (q (w 0x2fc0c4809f0116 0x202418485d3017a 0xa7c3f1408b8f6e 0x49e53a82bc8193) (w 0x4fe411827102b9 0xbc1b084dd10f9 0x56c05a809701f6 0xb641858389014a))))))) (q (q (q (q (q (q (w 0x1edc40482bd05aa 0x174c4d187e28287 0x1dc3db8143027e 0x8441b0815a827f) (w 0x1614411829f10fa 0x260407d80090f6e 0xf5c1b7814282bb 0x202416b812706d6)) (q (w 0x50e4c080770f6e 0x6bc0ae81cb0ba5 0x3220a1c7b70286 0x64c0c5845d16d2) (w 0xdbc09f83768193 0x2d404883d506d6 0xc242e9808b0c1a 0x1adc04f80c905fa))) (q (q (w 0x1e244cc80f701da 0x26042d484410286 0x20240bf80770876 0xedc05440778f6e) (w 0x2f405a839907b2 0x25a045c09f00be 0x97c42280bd0732 0xb645bc40918406)) (q (w 0x27e15e8010812f 0x42054c5f90021 0x56c4ce40c985b2 0xa4a09fc827003e) (w 0x227a0a1ca770632 0x9d4533415d854e 0x74609080508317 0x84644383a910ed)))) (q (q (q (w 0x1972027c499009d 0x15fc132421d87fa 0x742120c47f1652 0x7140e8c5f1049a) (w 0x271c149425f8526 0xa0e16c8ad1124a 0x1da215ac07b03b9 0x2e218cc76b0052)) (q (w 0x1abc36f88f1090e 0x1b8446e89e90dd2 0x4fc108434d8b56 0x56c3ab413f910e) (w 0x1abc05c89e886ab 0x1b7c37488dd11e2 0x6ba05cc5ab0dc2 0x65459741cb8396))) (q (q (w 0x14f443f436b96c6 0xdc634d874486df 0x293a1bac6010acd 0x10b42a143778a1a) (w 0x182c40d43858872 0x82c119439995ee 0x82e28684c11366 0x180447889791051)) (q (w 0x63440c88ed0d16 0x82c40a8445085a 0x209c40b8af7005a 0xe6403f854f06ee) (w 0x205203fc50d0982 0x1f6403f818d8872 0x7260e4816880ff 0x21ea119c0e111d9))))) (q (q (q (q (w 0x280420743778056 0xede21688148733 0x16cc03382251195 0x63440b422588fe) (w 0x20a41db8819044a 0x14542cf85af0802 0xede40d88271042 0x11fc1ecc4011051)) (q (w 0x20ec09c8a4087f3 0xf841fc83d90b66 0x10e421688171032 0xedc302873f102a) (w 0x1fc40e88270a72 0x1fe067816b1036 0x33e2da847711c5 0xa5203fc07f02d1))) (q (q (w 0x18c44bc88cb007e 0xda40bb403f88fe 0x7f40cf875c8273 0x15ec4eb877b03c2) (w 0x14541f087d50446 0xa5603f8759022a 0x354229894111d9 0x99c12d82df0e62)) (q (w 0x2af401e43b78616 0x23643548633134e 0x24fc23b847d033e 0x23b4490877b0d16) (w 0xf8445b80d501de 0x137c1db8295022a 0x14544f781ad0f36 0x10fc44b875900fe)))) (q (q (q (w 0xedc4cf403d888a 0x1d6428a89ef007a 0x10fc44b84d30022 0x2224433807f088a) (w 0x10b4433403d8fe6 0x10e443c403d807a 0x7e201ec03d052b 0x214a1dbc1e104b6)) (q (w 0xf6629c86bb11ba 0xfe6008810515fd 0x50a01ec03d10cd 0x135c1be833b131a) (w 0x100401e433b8982 0x1304016820a86fb 0x94c2bb402d8a2a 0x24fc1c3890e8417))) (q (q (w 0x153c19585e50e06 0x14e43a689dd08e6 0x16cc23f85a90a6e 0xfd4012803e8807) (w 0x2364478894d07d2 0x173401fc6f10dee 0x10e43a383e104fa 0x16cc23f807f0e8a)) (q (w 0x100e01e8403007a 0x1d1a172c2e50b01 0x10f44864409920e 0x1004201445b8812) (w 0xfcc0b582110e92 0xf8401f440388b6 0x25e201fc47f04fa 0x15c42b489751252)))))) (q (q (q (q (q (w 0x2b2c2e68a0700ce 0x100401e85b3007e 0x215a033c45b00fe 0x5ac1088067088a) (w 0x19e201845b07e6 0x14542cf82b90e95 0x100e22288588573 0x19e03389110571)) (q (w 0x10c4033842d0e89 0x4a4028406780ce 0x19e03381688573 0x10c41bbc37710d5) (w 0x99222ec43d0886 0x124624382f1032a 0x12963d088830cc9 0x4225ac03f0c41))) (q (q (w 0x14e444e44d3851e 0x13fe06e8a4089bf 0x1d9a286c1151625 0x3a28bca23163a) (w 0x42007c019002a 0x663f28015805a 0x127e2af849f1379 0x41c07981e300a1)) (q (w 0x29dc006857b0166 0xede00683b7057a 0x74a29ec43910b1 0x23a453b803304b6) (w 0xc344d6824309f2 0x14e427f876d05ae 0x80c2d983e1098a 0xf4534879105f2)))) (q (q (q (w 0xddc43583a90d1a 0x14f4224851300fe 0x167c2028067026e 0xb0435841d38022) (w 0x237427f85cf0eda 0x103423986990a6e 0x83c1a4836500a2 0x130400a81e50356)) (q (w 0x1fc08a81d31116 0x1a3401e85b307c2 0x19c09b84490a26 0xddc43583a90022) (w 0x222a00ac4050a7a 0x101429e83770032 0xee41bd813a8033 0x1f6c2c78a668277))) (q (q (w 0x267c05982890612 0xaec07781e3018a 0x14e427f876d0fca 0x1e4400a82bd0032) (w 0x1a3401e85b314d2 0xea41f085130b5e 0x14f4435844906ee 0x4dc03f859f080a)) (q (w 0x56008800d00ce 0x5443d842d10b1 0x54305854a802b 0xc3453387da802b) (w 0x29c42ec40198ba6 0x144106825b0b2e 0x414358857b051e 0xedc0e2800d05ae))))) (q (q (q (q (w 0xf62cf85150802 0x440e3833b0059 0x10b4432402d8a2a 0x8943b440c58422) (w 0x6ae3b387730872 0xf7412d813b06e9 0x78c4cf806906b6 0xf4462844900a2)) (q (w 0x19c09b82d70d62 0x442d780150952 0xc7201ec5150b3e 0x2c4417482ef0aae) (w 0x67c423824111c6 0x11fc2d9803d0356 0x16bc1be802d0bc6 0x101408a81690a2a))) (q (q (w 0x19c03f80050b3e 0x52a034c0150b96 0x1e413381270382 0x12cc39183c9045a) (w 0x1bec3c786af08a6 0x1dac310819f0922 0x19c03f842d10fa 0x16cc0168069001a)) (q (w 0x14542cf80110b5e 0xa1203cc5cb002a 0x99c02b85d9024e 0x44c38f83c90282) (w 0x1abc10e84530966 0x1bdc37d8635129a 0x120c06e878b0dfa 0x21540cf84910b9a)))) (q (q (q (w 0x1d9c511885b0a2e 0x19c03f807910be 0x16bc2d9802d001a 0x5428a859f0022) (w 0x108c42b40798b96 0x38c3c540dd8872 0x163c2cb84a70032 0x10b4028885b023e)) (q (w 0xb5c358803d118a 0x5403f85e300f2 0x4403480dd001a 0xdf42e5802d0a2a) (w 0x31200ac06904d2 0x6600a83f3149e 0x12ba016c51504d1 0xb400c403d9292))) (q (q (w 0x541f980c50056 0xb621c88648033 0x2c64527406990ee 0x5400c806902d6) (w 0x6601680c4802b 0x19c03f82a30029 0x1194235800e802b 0x12e44798ac880cf)) (q (w 0x1e64fc874880d3 0x13c203fc60b0025 0x272c47e86f1079a 0x12f42a885390a0a) (w 0x3162d984190b66 0x16cc1f083bd04f9 0x38e16b801081bb 0x4ee0e682d50519)))))))) (q (q (q (q (q (q (q (w 0xb5c13882f514cd 0x314479862082d7 0x6ae2bf8b10818b 0x11fc08a819f0775) (w 0xf2c23e84ac83a7 0xce019801083cb 0x42101c6970021 0xa1c0084105820a)) (q (w 0x3de07b8010841b 0x8761e6853f13e9 0xada112c2730021 0xdba116c4b911e6) (w 0xb9c184895b133e 0x19b43904241880a 0x1da433c8241053e 0x1e3430d82e504be))) (q (q (w 0x236447886af03da 0x11fc3b286df0dd2 0xad416c837710da 0xa9400884d50536) (w 0x16a43d984050b96 0x7b601582a70e8e 0x90634a86fd142d 0x9a6120863902e5)) (q (w 0x420e0c1c10021 0xa34008427391ae 0xa1e1488010850b 0x42144c2cb0021) (w 0x3fc008428d85aa 0xa3e149801081ff 0x42076c0ed0021 0x3ec00840f381e6)))) (q (q (q (w 0x41e083801081f7 0x420e2c1c50021 0xb44008427184e2 0x71e0e380108523) (w 0x420e6c1cd0021 0xa2c00841cf839e 0xa4e4d180108517 0x4215bc2e30021)) (q (w 0x29dc00842bb8cca 0x4ae0958010857b 0x42165ca3b0021 0x1f2400842d19532) (w 0xb5e492801085ab 0x4216ccb030021 0x2c0400842e39012 0xba65ad801085cb))) (q (q (w 0x42069c0d30021 0x2ac00842ef8cf2 0xbd63d580108157 0x4217cc95d0021) (w 0x84c008433b906e 0xc0618080108427 0x421b2c4150021 0x774008436186c2)) (q (w 0xdbe4ed801083bb 0x42098c1310021 0x269400843758d62 0xdf6453801086f7) (w 0x4214dc29b0021 0xd0c00842238446 0x7d60fa80108687 0x4219fc33f0021))))) (q (q (q (q (w 0x2dc00842df85be 0xcbe1978010816f 0x4213cc2790765 0x1274008420f841e) (w 0xed61da80108767 0x421dbc53b0021 0x25bc00843898712 0x3be07780108773)) (q (w 0x421ddc5850021 0x56c00843bd8b8e 0x100657e801082b7 0x420d7c1af0021) (w 0xd54008425f84be 0xc8e191801086ab 0x4203bc0770021 0x49c008413f827e))) (q (q (w 0x25e04b8010824f 0x420a1c1430021 0x25b400841cb8396 0xad615a8010882b) (w 0x42141c2830021 0x137c0084419894a 0x4ee09d801088cb 0x21ba008c16b0021)) (q (w 0x22f20b5c875002a 0x143a182c885060a 0xa9c40c446b8982 0x12f42a8804088e7) (w 0xa9c49b8748893b 0xa9c3a444a59032 0x13561528818894f 0x137e2e282710b35)))) (q (q (q (w 0x13c61e483d30a61 0xfee56e89e707f5 0x1d1a27cc2a70e99 0x7b440b450f854e) (w 0x205a0f6c84f10f2 0xecc165450f8a1e 0x324303851f0b5e 0x144e15388168767)) (q (w 0x1ecc1d981ed10e9 0x10143f081ed90d2 0x145421788688a2b 0x2b3401381ee8a2b) (w 0x14e446e88ef07b2 0x145e00f854283df 0x1dda1d4c02b0751 0x65451943198632))) (q (q (w 0xb6c09c817c8a63 0xbc04a4139840e 0x1f8c21b8524805f 0xa3c0e087e2812b) (w 0x5f64c182a50b1a 0x26aa16dc2a51305 0x12c5a083c907a6 0xc9414981f70a06)) (q (w 0x1f8c4c181c104c2 0xc8c076876b032a 0x129443d82db01ee 0x1e3c4c1858d02fa) (w 0xa9404f404b85fa 0x1edc17d804b02fb 0x1edc0be404b9306 0x69c2d5417d9306)))))) (q (q (q (q (q (w 0xf4c16d82f510fa 0x99c3ed887b0e46 0xc44186860304a6 0x213c443804b02fa) (w 0x5f64c188890f6e 0x21f41b080d5002d 0x1edc29282b510d2 0x260c15282c11306)) (q (w 0xb6c2928446802f 0xc541868603002e 0x260c2d4817d04b6 0x12c3db884f110e) (w 0xa9415a40179112 0x5c285885710fa 0x5e3f189830f6e 0x1edc22382b50fc5))) (q (q (w 0x260c04a84a50b52 0x1d8c16288268097 0xec42868818812b 0x69e0e3816882fb) (w 0xa1a16dc58b15d9 0x23c44a7428781e6 0x1cc0b442f591b2 0xbee21d86b480e7)) (q (w 0xbec07982d50fdd 0x1fba079c0730f3a 0x3ce079800d03ba 0x77623f85511099) (w 0x5a2191c2fb01e5 0x290c1a9432584ce 0x120425788df0a7e 0x236423f894e86a7)))) (q (q (q (w 0x154417a43b191e2 0x11fc05c450d88fe 0xd4626883508173 0x8042be86770081) (w 0xb82020cae50bce 0xfd41fb838f01be 0x1b0c357824881bf 0x8062a886df0dd2)) (q (w 0x5a2124c5c10021 0x107c3a4425b84b6 0xa8c21a8755003e 0x10a43aa42e1886e) (w 0x40615282e10202 0x404215845d0ad5 0xa8c17084a9054a 0xb8615187448203))) (q (q (w 0x5a21c7c2a30e91 0x406080829b8536 0x89420fc0c909a5 0x13460e2828e88bb) (w 0x2de28180b71069 0x5a229dc1c502d1 0x16d42e841c38386 0x55e13a81568a97)) (q (w 0x144405480470779 0xef60608720808f 0x206c40b80291031 0x157e08088188a23) (w 0xe3a0d5c1ab1615 0xe3e40c85a91306 0x215a03cc98300f1 0x260c22445678872))))) (q (q (q (q (w 0x159c0b483b30b52 0x5a21c7c38f0abe 0x5c40c43b38a4a 0x21f428589828acf) (w 0x260c17985698096 0x15c62b3804b10fa 0x1ba435785e300f9 0x159c4c185690b56)) (q (w 0x6e4178829c80fb 0x1f43b581f51032 0x1b8435d80050f1e 0x159c2d586df11e2) (w 0x260c025887d0ad2 0x1c8a03ec571110e 0x12b442b83d300ee 0x15a42d586e90d5e))) (q (q (w 0x215a03ec07d1306 0x178c03e87c100ee 0xf4c3e240778ace 0x260c2b480770e46) (w 0x3dc111816880ef 0x1f43e080770ed6 0x1de2b385e30f6e 0x260c03b84a510f5)) (q (w 0x1f60ff816880ef 0x5a20fac0e3051d 0x146c0b442238382 0x146e0f18168853b) (w 0x32416b83a115a1 0x159e2cb84d28743 0x72a0fac0f703e9 0xd3443341cb851a)))) (q (q (q (w 0x14c43b3434d8f16 0x11722b4c78b0a63 0x73c0d7445d81da 0xc0c0508090835f) (w 0x17e004805f0116 0xae2048c00d109d 0x171415f8149019a 0xc343ed81f104e2)) (q (w 0x7d426881c105ee 0x28600680f701c6 0x27c18587cf0bf5 0x134417b8401082e) (w 0x1440e581c500de 0xdf42d281230252 0x158c1b140cd801a 0x16942fd841d0ac2))) (q (q (w 0x12841598b1a8247 0x13400741cb88ea 0x72c091846102c2 0xc1c0498549074e) (w 0x341468289013e 0x34c1f784a907b6 0x136217883500a2 0x7040f882f70619)) (q (w 0xb541a2804d051e 0x194037807500a2 0x28423780cd0292 0x10bc006837d0122) (w 0x130a026c4a90a4a 0x9c42d284df09de 0x93c02a406f8b8a 0x1bc2ca8413023e))))))) (q (q (q (q (q (q (w 0x1562e285a50bf6 0x1be250849902bd 0xa140f581f300a9 0x171415f806f04e2) (w 0xc343ed80a904e2 0x166409d4055801a 0x78c0298521083a 0xc240e0829303ee)) (q (w 0x16942d4858d0bde 0xa2c185887280df 0x1940378055013e 0x3ec07680510252) (w 0x34217837d009a 0x2dc2d5404d8142 0x292425986ab132a 0x112c023883480ab))) (q (q (w 0x3402a828d1682 0x13403b40559492 0x219a026c93502d2 0x15a4433406f94c2) (w 0x24626d876680eb 0x134402881290351 0x152049c45d0192 0x3dc15984a90a4a)) (q (w 0x1ba435780748143 0x17c05488350b56 0x3240508267061a 0x3ec02880f70952) (w 0x99c045405f88ba 0x1d4048805480eb 0x3ec07b805100be 0x149422e842f0126)))) (q (q (q (w 0x20d41a640558952 0x1f6c14480a9097e 0x56c2d4860d001a 0x1ba02fc4a900aa) (w 0x1ba03ac83506be 0xb0414680470896 0x3402f8075062e 0x56c2d484a90c1a)) (q (w 0x5a4026842f00aa 0x2172026c93500ee 0x10c44314055818a 0x13603b804d085e) (w 0xc5c18882710de9 0x5a202fc1f504e6 0xba40b4406f83c2 0x1de14f816880eb))) (q (q (w 0x1e5c17e85d50582 0x1cb44c786fb0902 0x23b449f86a90182 0x282c556408b809a) (w 0x27c20a81af1096 0x14e418e889f046e 0x2b34060872d0116 0x24fc4c786a90df6)) (q (w 0x11d442487cd11da 0x1e5c17e847d08ee 0x1ddc45e804d0902 0x35407b85e104fa) (w 0xaea045c04d07c2 0x24606487cd0c1a 0xe32049c3b310e9 0xb0402680a18342))))) (q (q (q (q (w 0x22ec0718777117a 0x24439640a98192 0x1f3414685d30152 0x149412f40918952) (w 0x2a60b4804d080a 0x21b205bc59309a5 0xd843c940cd86c2 0x131c1f8883116ca)) (q (w 0x34e06683e1000e 0xf2416880490a01 0xfb4256899910c6 0x23640cd86a70e5a) (w 0x46c25b84811652 0x224c05488250f2e 0xc0420282ab0c02 0xf841f9828f0362))) (q (q (w 0x1262698271009a 0x224c41289e30eed 0x29fc187411f87c2 0x148a091c2f7042a) (w 0x111409181cd0382 0x6c400a868d0c02 0xda41b2412984e2 0x4a4049413b82ee)) (q (w 0x6c418080b705f2 0x1262698049051e 0xc0429282e901a5 0xa3c0d88049009a) (w 0x1fb4017412982d2 0x9141868177119a 0xaac0d885ef08b2 0x16341178138805f)))) (q (q (q (w 0x134202802f0bf6 0x6c418080b705f2 0x134c1128271051e 0xa0c1d28b30805f) (w 0x57e111858c8273 0x4e40ad802f0251 0xbe17c828f0362 0x6c42d483010151)) (q (w 0xbe0178049051e 0x6c410a82430619 0xbc2698271051e 0xa3c0af828f0446) (w 0x7c28a8854805f 0x1341d4890b009a 0x541e2404982b6 0x1d9c0ca81dc8153))) (q (q (w 0x13405484450f16 0x2a408f80928153 0x1dea049c915009a 0xa6444b879b0a66) (w 0xbc02680931052 0xecc06940938092 0x1d402680490126 0x26b42d684ce8093)) (q (w 0x134416f87db00a2 0x105402f828f0362 0x4ea03ac4d304e2 0x2aa049c28f1536) (w 0x3441bf81650746 0x6bc222843d0b5a 0x105413880750126 0xbc2b3860d09a6)))))) (q (q (q (q (q (w 0x111a03ac04900be 0x181c015833f0a2a 0x1014024805f00ea 0xa442a4049809a) (w 0x1d6182887480bf 0x13402fc40500be 0xbc21b84410886 0x8940ac402f8092)) (q (w 0x174c0a580510fb6 0x2dc0e084d1049a 0x5a4017828f0362 0x1e5c2488776805f) (w 0x992024c5b3104a 0x21aa049c5b30f82 0x29a4054c1690a4a 0x13444b87911036))) (q (q (w 0x101401483048157 0x21540148912816f 0x1104026860b086e 0x2dc3e684ea81a3) (w 0x1340148289051a 0x1f6c099805e816f 0x13405b84370f66 0x11040178289051a)) (q (w 0x17e0b480d10886 0x5a402f800d06f5 0x134202844700bf 0x217c00d40b787e6) (w 0x2dc346850302d2 0x20400340b7809a 0x31c3ed8977023e 0xa34071804d056a)))) (q (q (q (w 0x5a400684450512 0x20602f802f016e 0xc5205bc5d70f65 0x20405b828d05ee) (w 0x1f6c0b440c7805e 0x2dc063828901a3 0x1592040c02f0102 0x1c82063c5d503ca)) (q (w 0xecc3b488790142 0x56c07182c1009a 0xc52050c0a90192 0x23d43c885d301a2) (w 0xb0402688971036 0x2040068289051a 0xbc064815b00be 0x11c401f895281a3))) (q (q (w 0x47e2d9847f0ba2 0x193423e80cb1651 0x15642a088ed004a 0x27d449f868f0b6e) (w 0xf4c0d086a913aa 0x20a43bd87310182 0xf84068811f116e 0xb0402680050142)) (q (w 0x17c064815b01c6 0x3404f82370102 0x2d943cd4025805e 0x2744050c8290ef6) (w 0x32e1f084050f82 0x225c40d88f50f21 0x65404940cb8196 0x14943b4887905b2))))) (q (q (q (q (w 0xb9c06580ab02d2 0x9405882e30576 0xb040268405001a 0xbc064815b01c6) (w 0x224a012c08100be 0xc8c44f40818122 0xb0406580a88123 0x178c064815b01c6)) (q (w 0x1343c8881b05e2 0xeca049c05f005e 0x11c44640a980be 0x34c00385090fca) (w 0x180444980a910d6 0x1343dd8093112e 0x3240ad828d01c6 0x24e012805f005e))) (q (q (w 0x71c16a88730269 0x101429285f101a6 0x3240ad80e3009a 0x27c300830b00be) (w 0x5a40178025001a 0x120408d836a8157 0x2ac3cb88250eee 0x38c160804d0c02)) (q (w 0xbc01280c902b6 0x16cc24840ab8126 0x21e43b488170f1a 0x23c44e4881e8197) (w 0x16cc2e886f1007e 0x2a406583e10142 0x38c160860d002a 0x9402f80c902b6)))) (q (q (q (w 0x24c05587c1005e 0x21ba01fc04d080a 0x153c1a484e1107e 0x23641d888cb081e) (w 0x29842e885030de2 0x101429285f1021a 0x17c144828d0582 0x56c2d4847f0b66)) (q (w 0x5a4026802f0192 0x2860e281fe8127 0x2ae090814500a2 0x2ac1588a4908e1) (w 0x5a412684450b5a 0x16cc23f80930102 0x56c160804d0bc6 0x94185805f0192))) (q (q (w 0x9da040c03f005e 0x22bc00d40938c02 0x33443a401b800e 0x2ac01c85030036) (w 0x3240ad81d1088e 0x93401780250616 0x1014292803f0be2 0x94049805f009a)) (q (w 0x100c01cc08102d2 0xf8c050408180be 0x140c185800b02d2 0x93411a85f08017) (w 0x21ac003800b02d2 0xe404088930152 0x101402f8025007e 0x2592005c02f009a))))))))) (q (q (q (q (q (q (q (q (w 0x2c02680290882 0x942548914804b 0x134222801a804b 0x1414222889e805f) (w 0xad4026817b005e 0xbe09b80d902d2 0xe0c0f7839b102d 0x1b8436f88dd0d86)) (q (w 0x12f422289690eca 0x7b4436815b0a0a 0xad401780f910e2 0x2c07f840502d2) (w 0xbe026813701b2 0x1340128405088d 0xe6005802f01fe 0xfe005802f12c9))) (q (q (w 0x1c7c02fc6a90181 0x21641fb8419127e 0x2c06a84ab10ce 0xfc1f0813701b2) (w 0x206012804d005e 0x204049c27d10b1 0xfc1d4800b01aa 0x206012804d005e)) (q (w 0x180443380930751 0x9400580d50102 0xe4026803f005e 0x24fc02f8726804b) (w 0x222c26783f704ce 0x35402381e30ede 0xa41f0800b01ee 0x1340b480650526)))) (q (q (q (w 0x112c15a8898805f 0x1442858169005e 0x2c07680fb001a 0x22a017c503004a) (w 0x99c48b872d07a6 0x1341d48137133e 0x2c07680fb1096 0xbc0b480251152)) (q (w 0x5a2017c02f10c6 0x6e026802f0036 0x21b413381810779 0x3e40b482b5133e) (w 0x5ac43780b705de 0x3fc00d886b004a 0x6c4b284410016 0x2174222800b8016))) (q (q (w 0x2e0058015004a 0xfda00dc79902d1 0x9e43b38a2309e6 0x36416684450f32) (w 0x1674300800b026e 0x189a012c3e102d2 0xe1a017c60109ca 0x24fc46e86750666)) (q (w 0xd3c38183cd006e 0xf8420889c904da 0x9f4073847f0b66 0x94005800504ee) (w 0x260c4888015078a 0xea44c140258b52 0x9648485a9004a 0x175201bc51f02d1))))) (q (q (q (q (w 0xa940054039858a 0x11e0fd8168807f 0x2752026c2a70e95 0x5443f4065833e) (w 0x1cb401487208103 0x16f41cf408b8e46 0x28628b88188127 0x1872054c00b0625)) (q (w 0x9d416740ab802a 0x32e28284fa816f 0x127a027c5a5009d 0x2a441d440cd8b46) (w 0x34e2de853481a3 0xea206cc4bb0751 0x157420d40ed896a 0x3e60ed811c81ef))) (q (q (w 0xd4a07dc31b0661 0x141424e40ff8332 0x47e1308168823b 0x5a2090c26302d1) (w 0x9740b4412983d6 0x4d60f981688267 0x5a203dc07b02d1 0x7e40b4413983be)) (q (w 0x5160fe81688277 0x53a0acc1a709b1 0x5422f415b88ae 0x72419c889082bf) (w 0x2fc02180ba82c3 0x130427a84d68087 0x1d5c00f87468177 0xd6c28d83dc82cb)))) (q (q (q (w 0x1f40f4804682d3 0x54c053805082d7 0x29e0c7819302a2 0x94449803f1035) (w 0x10341d7840a807f 0x15140dd84ca82a3 0x606078874a82ef 0x11410a822300f9)) (q (w 0x40440a40458272 0x68608088168327 0x135a022c0450275 0x1f209dc5470386) (w 0x2d20d4c22b0462 0x51411783290b92 0x2d6074812100fa 0x3a640b80071031))) (q (q (w 0x2f404780a3001d 0x49447340438086 0x28e19e800a811f 0xc3408f825b0261) (w 0xa9c3a2413185fa 0x28e05181af902a 0x6a0d8c00b0a1d 0x9fc476401b8c06)) (q (w 0x58628381608377 0x1664077835901f9 0x42a07ec285051e 0x12f43d880270736) (w 0x1b7c36186e10d76 0xcb4264410b8b56 0x17542db810a8383 0x42e33485391396)))))) (q (q (q (q (q (w 0x152c525853f0ba9 0xdb40d4854c8387 0x141c0ac84d7066a 0x237450b41c5834e) (w 0x14c0b541c7927e 0x10bc0514053808e 0x72c00b80e88397 0xe2c2f1850902f6)) (q (w 0x13c049800e802f 0x13e00685ff0786 0x8e20bdc8c301d1 0xa42524017802e) (w 0x13e064804e8397 0x69c07182bd0389 0xc942a9807c839b 0x7462768990839f))) (q (q (w 0x1abc22982a70e31 0x73c0c081d10dd2 0x141c0d3804f039a 0x16ac00b800b0146) (w 0xe840648392809f 0x1d320c0c5ff0b7a 0x1cfc3a787510216 0x1b8446e800b0152)) (q (w 0x38c098410b8b56 0x11942bf89c28263 0x24fc4fd881d0b9a 0x176c15381cd91ba) (w 0x1b8400b85e30216 0x5c02781810b56 0x13c04488c2809f 0x28c21380170016)))) (q (q (q (w 0x2c00384a6809f 0x5c005817b0112 0x6c42318017809e 0x67c55e4017802e) (w 0x22601f874a809f 0x24c24c806708d9 0x340a380d308aa 0x8e2033c5ff019a)) (q (w 0x1352049c33d085e 0x251a051c0930752 0xc941a487190336 0x336240814509fa) (w 0x66c2f085df1651 0x34e24083e107a6 0x1c6403b80b50b19 0x33403786d101a6))) (q (q (w 0x2d61f085a302fe 0x854368818b00a1 0x96c0e4835b13d6 0x51402384fd023e) (w 0x142066c4c10b46 0x854533827508d6 0xc3408f812913d6 0x33428d806f0da2)) (q (w 0x178c05a8aa90f0a 0x1c6205ac4c100f6 0x1aa40dc80c1039e 0x2543b181c7047a) (w 0x140c41880b50756 0xfc40c80e9102a 0x172c0498017001a 0x24e15282390146))))) (q (q (q (q (w 0x24c0e5842b0471 0x28e13882848127 0x14205ac4c102b1 0x2fa066c52700e6) (w 0x3a2069c08d0242 0x16a4228410b9062 0x176a090c0930016 0x178c054801700ce)) (q (w 0x60441340678126 0x178c0548067054e 0x13040e240678126 0x7343708764828f) (w 0x29120bdc831103a 0x354370893f11ba 0x60629c83610eca 0x172c0a3817b09f2))) (q (q (w 0x24c005812100ce 0xa9c0504067802e 0x178c09f80a902f7 0x51c27c810a8153) (w 0x48405485cb0302 0x19c00b80930016 0x72c21381ae802f 0x5e04980170016)) (q (w 0x12045a8406788c6 0x19c00b81b08127 0xd615e8034802f 0x19e07180ef0775) (w 0x1d32054c00b0e7d 0x2544fa410b8016 0x1d1204ac82713f6 0x60621281218842)))) (q (q (q (w 0x5c2108247002e 0x218a0cdc8290317 0x24645485050122 0x34c05280b70429) (w 0x17f41928ab909e2 0xf241e988630e5a 0x169c19040a5801a 0x6be080882481a7)) (q (w 0x87a0d8c0b700a1 0x1cc0b041c58736 0x586006821480e7 0x185a0e4c00d0ba5) (w 0x344f541cb801a 0x27e006809e839b 0x1d4a0edc00d0da1 0x3441e41dd801a))) (q (q (w 0x78600687ec83bf 0x52a0f1c00d1045 0x341db414b801a 0x49e006812683d3) (w 0x10620f5c00d05c5 0x3401741ed801a 0x48e0068122805f 0x6a053c00d014d)) (q (w 0x34098401b801a 0x3600680448263 0x1e5a022c42f0d69 0x72418841ef85e2) (w 0x96c08f81db03e3 0x7d630681f38396 0x5d4053811f0619 0x116022886282eb))))))) (q (q (q (q (q (q (w 0x7c60e5811f03e1 0x7de24381990355 0x1120fcc6010911 0x1142168371004a) (w 0xd2c2468410808b 0x3ee01380fa83f7 0x70c010853916e1 0x5cc01c8383047a)) (q (w 0x18e41d482c5033e 0xfdc4c786fb0d2a 0xc32070c3e101c2 0x774188417383b6) (w 0x17fc4bb82fd04b6 0x146c0d8816083b7 0x10ec43141b180de 0x1ad402288bb0ad6))) (q (q (w 0x96c037825083bb 0x7fe08f816083fb 0x61c0a981fd02e6 0x141c44f417385fa) (w 0xe43968539039e 0x1aa40dc86fb0182 0x27b40e3823d131e 0x11444283e101ca)) (q (w 0x5d20c3c2fb10ea 0x1ec0a4818f00e2 0x7040bb864e80e3 0x141425e875f0736) (w 0xb6c27b41758d86 0x27d40d280b111ce 0x18f41b981910792 0xde42dd85a302e6)))) (q (q (q (w 0x5d4195832d1152 0x1af420683f50692 0x1bc437b88d9129a 0x1cc44f85390baa) (w 0x1c4505812501ea 0x212423a847708fa 0x22141f08137115e 0x183441282fd02fe)) (q (w 0x1ddc2e584a903e6 0x1ec17d8875030e 0x1140ee86b510c6 0x17540f2869280e7) (w 0x237434786a70a96 0x2c6073869911b2 0x221403989211196 0x218c17d8875008a))) (q (q (w 0x2c4490407383ba 0x22142408825096e 0x21d40398797008a 0x1ce0ee886305f6) (w 0x1c426e83350681 0x1e5c44f82fd0a0e 0x175408d85370a72 0x263c0dc86fb104a)) (q (w 0x9f4476823d117a 0x21d43bb814901aa 0x11444282fb030e 0x77435a807b021a) (w 0x29a038c07310c6 0x23c2df40738392 0x1ddc23482ff0bf6 0x47c16281cd02c2))))) (q (q (q (q (w 0xc3445d832504b6 0xbf435a82c103b6 0x120445e879700f7 0x114442847508fe) (w 0x12a40fa408f80e2 0x77416287770b96 0x3540bc40a780e2 0x5841e985e102a6)) (q (w 0x96c08f872d07c2 0xc3403b890b0682 0x11444282c100f6 0xb143bb86b5011e) (w 0x29c17e807103ba 0x46c13f892080f7 0x221403d8797011e 0x218c21d8875008a))) (q (q (w 0x1c641286b500e2 0x1c603889150d69 0x153203dc1af1175 0x23e03e84d7023e) (w 0x1e2053c35d0111 0x943994079808a 0x1c401282e08163 0xe1441340f5902a)) (q (w 0x243a086c0710546 0x943a8411b8752 0x1e4086811a824b 0xe34414410d81ea) (w 0x8b208dc2c50546 0x46c0af86f908fe 0x205c1e580e08237 0x140fc8439012a)))) (q (q (q (w 0x172c15188210b3a 0x88459b40958236 0xf4c1e68a9f0042 0x251418f8269047a) (w 0x49448782c501ca 0x3d40028071012a 0x53a010c079021a 0x194c0b880010c6e)) (q (w 0x14e429f8467037e 0xe41c18acd0c86 0x1bec46081c30a96 0x8f431c898f0d32) (w 0x39412088ed038e 0x494162890f07c2 0x67c0ca807102be 0x43403c80050042))) (q (q (w 0x9ec05880708003 0x27e2000c0a70002 0x260c3a44021808a 0x1e601287448073) (w 0x154447880eb11d5 0x3d421f8070812b 0x221a000c001014f 0xf5400740b1871e)) (q (w 0x1c421c869a801f 0x39621c885c81c3 0x38607083f3121d 0x7e2075c0250e69) (w 0xc9438740f58b3a 0x20a430081f3062a 0x24fc35484531552 0xa8c06c8233035a)))))) (q (q (q (q (q (w 0x38400080711406 0x92a010c35d0042 0xd3c49f88dd0c42 0x9b42088703079a) (w 0x7ec4bc80db01ce 0x16cc2a8827d08fe 0x23fc34c40d987c2 0x120426684b71242)) (q (w 0x3ac29c85050e7e 0x180407a81f30daa 0x1be4000815f004a 0x1024092815f01b2) (w 0x14022803901c2 0x840448071021a 0x861528001814e 0x962ab84830bc9))) (q (q (w 0x8439f82a90001 0x1c60d08876808b 0x7fa053c55f110d 0x4043ab40d984b6) (w 0x66c40c40db8e7e 0x21ec0c5889681c3 0x3ae2b7889481cf 0x24ba050c0a1104d)) (q (w 0x29c43d41018b76 0x1c6038886a814f 0x2152007c3d7001d 0x2162086c8570752) (w 0x18c021411b8326 0x3c0f0806d00a2 0x10e00b8878801f 0x592031c50716e5)))) (q (q (q (w 0x1354000406d8752 0x4942158044824b 0x112092c001137e 0x526022803f086e) (w 0x10140a482a50a21 0x14aa092c001024a 0x17420a4c0450042 0x5c414414f8376)) (q (w 0x54e01080010292 0x53e49f88dd029d 0x1c0c4ba856d12f1 0x8442d9814f0d52) (w 0x150c40b800101d2 0x54c0108149024a 0xcf2010c0211032 0x1140008021085e))) (q (q (w 0x2684010c00b0003 0x3a612d8160808b 0xa9c092c4211029 0xa9c05041498302) (w 0x11400f81490e92 0x108443140458042 0x3ce07988628293 0xb4022c0450002)) (q (w 0x3241098a36805b 0x69c14e814f8002 0xb60008045005a 0x116000804b0e91) (w 0xcea025c2bd09ad 0xe24047821314e2 0x13d405d8159073a 0x2e43aa408f8982))))) (q (q (q (q (w 0x23a05dc0010016 0x40d3802d0b96 0x54e08b874a811f 0x1d2404780610172) (w 0xb401087550242 0x27c11b80c68173 0x1cd417e830d0582 0xc9446e86af0946)) (q (w 0x16ac0e886e10dd2 0x1ccc0c58749000a 0x1840a980c78002 0x1d640d3808f07f2) (w 0xb405c80210eaa 0x894143408f8002 0x48600083f88173 0x14e1cb805306e5))) (q (q (w 0x7b205cc0010171 0x3ca0a9c0010c06 0x23e000808f054e 0x1532079c0210e7d) (w 0x40c06681a900a6 0x172c19b850700c6 0x40d380b9005a 0x32016c08f102a)) (q (w 0x50c144809f04b6 0xa7405c83b500a2 0xb6000802d034e 0x14e000800b0eb1) (w 0x18e000800b0e91 0x130416082031429 0x744276806113aa 0x16cc4f0873503e6)))) (q (q (q (w 0x5c25483550c1a 0x1c2c1e9802d0e8e 0x40d38507039e 0x58409c804680c3) (w 0x4ec10780cd00a2 0xa1415e822504e2 0x69c28380610192 0x2a425484510002)) (q (w 0xb4010801700a6 0x2c3aa40618002 0x12a005c00100c2 0x69c03e82290352) (w 0xa9c005404b8002 0x23e000824880c3 0x9c403e804b01d1 0x38c03382850a4e))) (q (q (w 0x12e0008507034e 0x2d0419580b51185 0xf4c02587630f72 0x141c0e787190346) (w 0x205c0058815034e 0x186000802d00c2 0x4ac0aa808f001d 0xaf42c840678002)) (q (w 0x22ea05ac001051e 0x14dc16080c90baa 0xcac0ac84dd057a 0x1aa449f88dd1362) (w 0x1ddc0e7872d08a6 0x69c01688750096 0x18400580010a0e 0x2e61b3841c80c3)))))))) (q (q (q (q (q (q (q (w 0x2c09b806108a1 0x28a005c4a9005a 0xa3a030c0010522 0xb0405a4035806a) (w 0x69c14e80b48147 0xb420440b58002 0xb401a41038016 0x40d3829d0002)) (q (w 0xe1c1f48280806b 0x24fc3df89b7069e 0x9f438187050822 0xf842d9877d08fe) (w 0x1a3401c87590752 0x16a42628519085a 0x4ee00081ec8073 0x840af803900f1))) (q (q (w 0x4054800b0206 0x2a61d480b08073 0x12c43481d30ed1 0x3d443c8a6d085a) (w 0xb442a8015005a 0x1c8c1e980648207 0x12c0e782c10ed6 0x69c06e85b3016a)) (q (w 0x421680a9053a 0x1cc449f805e80cb 0x22243bd81cf11b6 0x69c025868d00bf) (w 0xe4081842d053a 0x1dc20a1c0010016 0x29bc16080e31452 0x50c2d98065016a)))) (q (q (q (w 0x54016842d0152 0x400580390206 0x38e00080e28287 0x5bc31b83e502b5) (w 0x1d9c169865301be 0x4dc10e89d510be 0x1bdc4a686fd0c72 0x1d9a06fc5b30ba2)) (q (w 0x9423c80df033e 0x23c425c8ab104b2 0x21942d985d10de2 0x13142a880e3029e) (w 0x69c01a82c10206 0x219a012c001053a 0x50c42e802501ea 0xe4002800b002a))) (q (q (w 0xd6055862e804b 0x25c0e582b70391 0x205204bc0010c0e 0x207c07a882900ca) (w 0xe40168817002a 0xa12005c00b004a 0x426940258002 0x196000828e8073)) (q (w 0x41a055c0010209 0x411240df8002 0x41600081bc8207 0x322083c00104e1) (w 0x404f40c98002 0x4ae000812a813f 0xb5a0a1c0010595 0x4172414f8002))))) (q (q (q (q (w 0xce000803282b3 0xd820adc0010425 0x41b741658002 0x5c6000837482df) (w 0xd0a0b9c0010591 0x419741758002 0x5e600081e882ef 0xcfa0c3c001055d)) (q (w 0x41dc418f8002 0xe00080028323 0x8320c9c0010535 0x41aa419b8002) (w 0x4fe000813e8343 0xa0a093c001024d 0x423241a58002 0x4600080108353))) (q (q (w 0x3ba0d7c00103d5 0x40d340ef8002 0x6ee00083a0834f 0x159a0dec001083d) (w 0x429d41bf8002 0x71e00082228387 0x3f2098c0010261 0x400640fd8002)) (q (w 0x42e000810a801b 0x34a000c001028d 0x19401280ef0b32 0xe60718038804b) (w 0x224a069c00b0111 0xa9c0694147885a 0x2164005814701a7 0xa9c04441478016)))) (q (q (q (w 0x73601684488397 0x1db406882c10169 0x34c44981cd0096 0x22443d803f10d6) (w 0x2c1bb82110b66 0x109c01fc02d028e 0x2d40108744816b 0x51e010875481a7)) (q (w 0x2d443182a701a5 0x219205ac03f0852 0x843a340d38236 0x10fc43a411b805a) (w 0x15aa0e6c02d10aa 0x22120edc2110152 0xa9c44240818102 0xa408d4045808a))) (q (q (w 0x34208dc045028e 0x12c2d983190146 0x73443181db0a0e 0xb4022811b054e) (w 0x182c244404b834e 0xa74051c43f02ea 0xb40d3804b01a3 0x21d201fc0b5007e)) (q (w 0x39c44940438086 0x5c01488968097 0x5c15380528053 0xb401f814700a7) (w 0x14c2138862816b 0xfc00580450096 0x27c0324045805a 0x1f40b5825b1526)))))) (q (q (q (q (q (w 0x15c43185070002 0xefc3cb81970c66 0x54c00d81790116 0x2d409b81150c06) (w 0xa40158893117a 0x10c022840507c2 0x69c01f800b005a 0xfc07a88968003)) (q (w 0xa74051800b0002 0x601681a70002 0xa624b82fd005d 0x400584271035) (w 0x342015c001102a 0x1444412881b034e 0x4005802d0056 0x1b0c47880408003))) (q (q (w 0xae071814a8017 0xb608f81c70a39 0x192017c1c70391 0x106028803f8386) (w 0x11601081810e8d 0x12f43a0864706a1 0x14406f803e8097 0x4941538044807f)) (q (w 0x22e0ad80fc80a7 0x144a020c0ef0081 0xe2022c04500a6 0x64401f40398156) (w 0x1544080874e807f 0x1c42029c54f0042 0x6fa04fc55b0782 0x146c2dd8ae102de)))) (q (q (q (w 0xa8408c809f0e9e 0x153c09e805303ae 0x2ac454e8a5511a2 0x28ac49f86c311e2) (w 0x16ac37586e10dbe 0x121c3a8810b000a 0x8439980e305e2 0x4010898b0002)) (q (w 0x6f42cb8ae080a7 0xf9c06a81a10a9e 0x2aac24d803d0a06 0x8402981951636) (w 0x1d1400082f1090e 0xbcc08540538042 0x840d0898b0002 0xb4015409f8002))) (q (q (w 0x15e439b825303ae 0x3c385855107a6 0x4ac0aa808f019a 0x3e000810b0042) (w 0x9640e283ad00d5 0x15441cd82190182 0x1d3c25e800f0e66 0x14c39a87510216)) (q (w 0x1b0c37086bb0042 0x1ba435786df11e2 0x42d586e7141e 0x153c34e8144801f) (w 0x1042dd81690a36 0x19c066870b07a6 0x1ae01080c90256 0xc940e7802f0619))))) (q (q (q (q (w 0x3c2dd806b03a2 0x1cd42d586e7141e 0x262c064802100a6 0x40108045013e) (w 0x512007c0210e8a 0x10428d802d01d2 0x324095808f019a 0xa9c007402d8b76)) (q (w 0x207424a8764801f 0x3cc3c28199090e 0x6dc3b2402f8002 0x14e000881d104e) (w 0xec0d183cf0095 0xb40208719103e 0x3cc410812b00ce 0x1b0c41880c9000a))) (q (q (w 0x1ba435786df11e2 0x12e000881d0eca 0x7242dd81c700f9 0x154c100830d103e) (w 0x67c38c8583064a 0x1c043b1845307ee 0x1ba449f86af0096 0x205441887650dc2)) (q (w 0x1440e80530192 0x3c41080f3005e 0x3e00080450042 0x5140e381c30361) (w 0xcc084402f80fa 0x8408380b7037a 0x16ec01740338192 0x84007804c805f)))) (q (q (q (w 0x18a007c00f1036 0x3c40c800f054e 0x121c178849a801f 0x11601087550332) (w 0x12e16382c30ca1 0x1e5a026c0590281 0x114a022c04503e6 0x272c39686fb0d5e)) (q (w 0x18340228049035e 0x843aa889f0bc6 0x444988bb0b66 0x14b2022c00f104a) (w 0x3641bc802b03de 0xfd408381c7065a 0x24fc47881bd00ca 0x1aa435380d501ae))) (q (q (w 0x22bc42484af1616 0x227c43a80210eaa 0x10401d818f104a 0x16e42bf80c902ee) (w 0x19c39640498002 0x1d540cc81a30f2e 0x71c04540538042 0x121c3cb812d00e6)) (q (w 0x24029804908ea 0x114406481770082 0x22140c780211126 0x2f2024c045001e) (w 0x2641e4872d064a 0x1abc0c184b105ba 0x17a438487070c76 0x843aa810f05e2))))))) (q (q (q (q (w 0xb41f588a880cf 0x14c0338797014a 0x10400488250f3a 0x8422880c902ee) (w 0x1482016c18f1126 0x56c006802501fa 0x4b406c8073038e 0x11d42438797011e)) (q (w 0x1040048049005a 0x32400788851126 0x26000804502ee 0x21d441282f10f79) (w 0x224c3cb84870292 0x963bb80210eaa 0xff432e82970099 0x78c31a893f0e5a))) (q (q (w 0xb9c35986a90aae 0x22bc3de84af0356 0x227c0108755033e 0xbc454402d8002) (w 0x17f4337811d005f 0x1aa4027845315e6 0x2124345893f0d86 0x843aa889f115e)) (q (w 0xba024c0010906 0x1b0c0a0811d00ae 0x227c35986a70c6a 0xbe00080210eaa) (w 0x8bc0ad80b900f9 0x13c405f81c90312 0xf2439685fd03c6 0x19bc01784b308a6)))) (q (q (w 0xcb41ef811315e6 0x26c41fe83f70cba 0x67c45788490092 0x36444f80210eaa) (w 0x2094016848308ea 0x218c00080c9110a 0x52443a8033077e 0x844428893004a)) (w 0x3c0048777008a 0x13 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,198178725844615177),(2,67),(3,66527433515093),(4,136354475270230),(5,562167573879150958306861173278835070058540),(6,1044937379943841927),(8,137451504132253),(9,1152991331984662629),(10,2040039),(11,17114497145),(12,16913473660),(13,17114603677),(14,13134568226422339477509),(15,139102516093015),(16,153),(20,140204444491935),(21,96768567271581),(24,108312969576589),(25,1139527266507939996),(26,136904767946854),(27,16712016073),(28,14295646365),(30,4685968444013859553312),(31,14295728262),(32,103364630298758),(33,136353669955668),(35,127554490237064),(37,15089999660526044823581),(40,9798992004),(42,4665449423243605285837823479038018),(46,108505150873358752861700110),(47,42207694915098217540047309693398982681),(48,12550701213),(49,14362001432),(50,12617810068),(51,41208826591512135330835990243956752415),(52,4686036001307275018300),(54,684615321202122776),(55,15503581351),(56,116556554829908),(58,9372062999814012649592),(59,12752224401),(60,16711745560),(61,136354542354552),(62,127555161325704),(63,9187491928450892882021),(64,117655798071382),(68,15033171992),(72,1117019165720248425),(73,1585320400987086865),(74,1022576860456651320962295840823),(75,139104932323485),(78,1585320401456799761),(80,117656066662454),(83,117656066457686),(84,136903559970901),(85,14295474325),(86,13134550210374361653293),(87,4219248806174810695723536633364614),(88,136903559970902),(89,76775866388575340004229286),(93,74958086852108865594122264),(96,193520556285969),(97,1720444882952626235),(98,314474552821523216905978691650),(99,631396573750882125624925495320),(100,2072765),(101,1612345298226176079),(102,13490077833),(103,4612172460519565484064),(105,13422788704),(108,1523889),(109,123705259687960),(110,38388006922706997457100825),(112,69277353426998),(113,1548445),(114,136904634441830),(117,1008874494372872279),(118,4685927911616743645239),(119,10537312390),(120,123153423269913),(121,442392),(123,38387896246749454301323311),(124,31435871780660140451487751),(125,32039855012066195602448421),(127,4612122915425166286873),(129,1466515),(130,160531650748420),(131,1532083),(133,15301640216),(134,117661972889724),(136,12618144958001673658393),(139,123709353558040),(144,14295531677),(145,77380661420849018443350188),(147,9482563306523722915976),(148,11879637157),(151,16710893622),(152,17114063005),(153,11879702673),(154,15637815461),(156,11745419399),(157,17181958289),(159,138552827412601),(161,1153060609405518012),(162,127555161342088),(163,16643981336),(167,17114833116),(168,1540278906820091926),(169,17114603665),(171,9224227824150619857043),(172,140750910373904),(174,1117018058624786457),(175,16710942744),(176,12483674284),(177,2251609936497299083896645445173292),(178,81372250054757),(180,1071984270166794375),(181,1044961568394117254),(184,12617752723),(185,3910984495092619116572),(188,2097311),(189,139102583201817),(190,117658347577367),(194,4686036011203483730014),(195,14020088505349395808284),(197,17114521721),(198,16711852086),(199,16980287645),(201,2072801),(205,801722105921855589),(210,140204712951956),(212,1878082416863412325),(213,38387453493361539004235796),(214,436896998315253785),(215,17181171857),(217,123323420585954958589034527),(218,1540298698364862486),(219,207266465685605),(221,17114833101),(223,15235252372),(224,13134550210374361849933),(225,1351813),(227,1417381),(229,123153423269943),(231,127556839047313),(233,38387453493357688700248089),(234,125352446558233),(239,140754602877087),(243,38388006945228844958466096),(248,140750106124445),(250,9372081032905025118365),(251,38387453493356587577974804),(258,1841999188716781584),(260,562167574183426718256319061290772257718327),(261,1657421977034260560),(264,138552828133500),(275,519972560685161018099072178292426002579486),(287,4058770141607484588068),(301,1450159),(308,37782068079683264107937804),(309,1855542427017584676),(311,4685968444562810036279),(318,4686035998007800537108),(330,1144051208039678036),(361,900805697582309397),(373,32040297760945562395926534),(378,15237582622516214161430),(396,9150598488138068492316),(402,1450129),(403,126035202730826948493983789),(419,1026937276964839556),(444,15053020595190753755202),(448,4686036001307274756156),(449,208915598254109),(456,114860939934234693262360653),(457,9445872513899271127228),(458,15495751454661412421644),(460,3579091736498079531030),(461,13208337187768711438383),(468,8322211925),(479,9150287705672744869909),(483,309517654655852341341196681236),(492,1878069771070382148),(509,2535568626940816239302623504072724),(553,193520556253201),(557,16710795288),(564,9113547359708362563741),(569,117655865049113),(585,208915598712915),(589,4686035998008270110752),(614,711652309847171095),(625,1603350193733673028),(627,123323420585954959998599200),(628,37782916796577929578676244),(639,37783433354946641343520793),(646,15237582618668124790806),(653,15503515783),(659,13490004103),(663,1711436585125765149),(664,12987408633587429023775),(670,136904231788640),(707,1585320400987086873),(710,17114325164),(733,15638257865),(737,193520556302353),(750,1010273924621897149609019056194),(766,1117003217701371920),(775,1751936540138848260),(777,1751958533056086060),(780,1842008532686258180),(784,208915733127269),(789,3350797),(793,25692699076967891776733192),(794,3547417),(796,3547421),(802,3350821),(807,262470492037476332793191841836),(838,17114800360),(855,3514721),(861,3416421),(862,3449189),(863,3481957),(865,3383655),(892,139654687866904),(943,15237573608719084118071),(946,25233924197),(958,14093884498193163231319),(997,7221384602531700378310817012285462),(1011,1603340847884836900),(1059,436899197472735254),(1064,13909417055807135875151),(1072,124826092322162295106363431),(1116,139646433435673),(1127,1878069770868924493),(1132,3383639),(1133,1531271707766267929),(1134,3416445),(1138,37783433323428041827393568),(1141,1720444885033345086),(1142,186922815889428),(1143,15385147566807795408932),(1144,3383679),(1168,423386199433068564),(1181,141295700902008),(1182,2941271),(1183,3416405),(1184,2892117),(1190,3449173),(1203,38387896264764402701156432),(1221,1026904286045216792),(1223,3514709),(1235,12617964804669589348377),(1253,208915598884965),(1259,9371648634557662142485),(1260,15385147564608570400813),(1279,37782510954693659118010390),(1287,3481969),(1297,125357748363373),(1302,4058752123909030936608),(1303,3984965147614192730144),(1307,139104933036264),(1315,1855551773201834004),(1316,109960827248721),(1333,4686036011203080994878),(1347,13208364209916567396390),(1359,15053020599039849799746),(1374,193520556679200),(1378,138553766912067),(1380,1711437685778587708),(1382,208915598368797),(1392,8781695141208057897161),(1411,208915598770267),(1416,4686022494356415168544),(1422,37783433354953239218593817),(1426,1585320400517308441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722680 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2192007c0011039 0x5442d885f00aa 0x2421680050002 0x96004842d10b2) (w 0x66424382f10079 0x154403c80970f16 0x2a016c01510ba 0xc3c12a825705ce)) (q (w 0x30406c8a2d0d4e 0x564241803307a6 0x67c0fb81ab0f16 0x1544016876705a6) (w 0x217c42e881510aa 0x324010801500f2 0x28dc28180d30c0e 0x10b401285cb0846))) (q (q (w 0x2c2005c0090b42 0x16a40408833018a 0x21ec000888110fa 0x1d52004c0090016) (w 0x4fc45d400b80da 0xb60508824804b 0xe6415682c702c5 0x27fc472849b1622)) (q (w 0x16cc23f819f108e 0xac0e38064805f 0xc9a019c0e301de 0xe4432782270222) (w 0x14a45648b070186 0x236447886af0476 0x2144535818511ba 0x142c37086df0dd2)))) (q (q (q (w 0x172c23f8ac50eca 0x209400085390b66 0x1161f9845a807b 0x205a024c1330289) (w 0x15440e9404d81ba 0x13e00f818f0eee 0x16ec0b4854f03a5 0xfc02788a910c6)) (q (w 0x7c0c787770192 0x10140058025005a 0x562005c0210012 0x181c0c784390a62) (w 0x1434353809d0032 0x394022811508fe 0x24005818d002a 0x42c28580ba8017))) (q (q (w 0x6600080210eaa 0x1e5c066819900cd 0x1ddc07181f502e2 0xa9c457889f005e) (w 0x16cc2e5847f0bc6 0x240058019022a 0x10142278001000a 0x3a012c0090042)) (q (w 0x64012800f807a 0x216a00cc00b0012 0x812012c0010872 0x1bc41e985dd0436) (w 0x3dc286896703ce 0x1dc4016c0690a0a 0x142d9847f0ee6 0x1434135402f8a72))))) (q (q (q (q (w 0x4840dc843910ba 0x9429c8b1d005e 0x45400a85b308fe 0x2c00c818d008a) (w 0x5ec108400b8012 0x841d48747080a 0x43401b8a368033 0x6443a86070286)) (q (w 0x10141d482110192 0x66000800b0012 0x23c43aa877d02bd 0x188406a86f102ca) (w 0x84085874704fa 0x40ae40258002 0x3b41538874805f 0x64012800f005e))) (q (q (w 0x2262007c0090016 0xbe000886d01ba 0x3b4438802d10dd 0x16cc23f8115000a) (w 0x134016c02f0a72 0x64012800f002a 0xb440f80090016 0x64012800f002a)) (q (w 0x224a005c0090016 0x2c00480eb0a7a 0x206c00581ca801f 0x101c43040198016) (w 0x25417a8a8711d6 0x3c2d986c311e2 0x22342828551097a 0x222c00c8893002a)))) (q (q (q (w 0x240058089022a 0x1bc431040198002 0x222c0078019004b 0x2c40d80010016) (w 0x1e2858006801f 0xea42d983e10411 0x22342828551097a 0x21ac0038893002a)) (q (w 0x2c4458009001e 0x21ac1d480250002 0x2c4458009001e 0x1e005881b0002) (w 0x40ea80010215 0x2e01087348013 0x3e309863f0209 0x209a00cc427000d))) (q (q (w 0x8406d82a70326 0x643a24025800e 0x2052016c021054e 0x218a016c02d0032) (w 0x1c01684290032 0x6423980628033 0x221403f8080805b 0x6443e80a7005a)) (q (w 0x6600080070952 0x142c2d581b70049 0x10d403840258012 0x1c25483a900f6) (w 0x218a016c0250032 0x94003802f8866 0xb9c0b98380807b 0x38c015830d042e)))))) (q (q (q (q (q (w 0x8fc0dc8060808b 0x9bc022825301b2 0x154428284bd01ee 0x11601685390b66) (w 0x71c00685bb0899 0x10140158033040e 0x4a4059400d8032 0x11a4030858f026a)) (q (w 0x96c06c83090022 0x7c402288a9001a 0x1d427f831901c6 0x14e401e887507c2) (w 0x22bc412889f026e 0x101400385e3028e 0xb42d980250032 0x442d400d8002))) (q (q (w 0x10fc305885d0026 0x3400a802d000e 0x1d240c58758800f 0x233c354400d800e) (w 0x4e40244011957a 0x71c0e1816100a2 0x582009c1070206 0x11c03e81390452)) (q (w 0x41c009806502d6 0x542009c0150336 0x1f9a00cc0cb127a 0x14e427180cb01f6) (w 0x1d6445c88bc804b 0x32015c0070042 0x1c01080e1054e 0x6e424087ca801b)))) (q (q (q (w 0x1aec46c800b099a 0x1b8436f81310242 0x262c3b28539018e 0x4fc010810b01e6) (w 0x2e000818b003e 0x412016c0ab02c9 0xe0c4778645004e 0x1d8c0cf84e707b2)) (q (w 0x1abc01682a71042 0x14e437086e911ba 0x2c004850b0eca 0x62c006801f027e) (w 0x1c00280430056 0x16f40dd83928013 0x24ec45d800b8192 0x1c000802b001b))) (q (q (w 0x1aec3618024803f 0x16ec35486a71152 0x4e439681450126 0x16340b080cf00ee) (w 0x66407f80cd01b2 0x40c083803f038e 0xe407181210f2e 0x51c457802b0262)) (q (w 0x10c431801f0a72 0x960038001113e 0x18d412a80030281 0x3543598a2f0c1e) (w 0x1942738a9f0076 0xb0431f8645007e 0x9c0dc8105001e 0x23bc56683830baa))))) (q (q (q (q (w 0x67c06788dd07b2 0x49c18640038a72 0xc940d782fd001f 0xf2439685fd0f2e) (w 0xac59280c10b0e 0xf341054027828e 0x146c175854f028a 0xfc01d852702d2)) (q (w 0x15fc0da82c102a2 0x175428185050122 0xc46c8a0f1396 0x1aa435386ad11ba) (w 0x1ddc0cf80cf004e 0x45400f8539004a 0x20944318421110a 0x24457889f028e))) (q (q (w 0x1c00080050086 0x164c0e381228013 0x7e01c80e30242 0x960d283ff029d) (w 0xb600480f10111 0x14fc04283d10729 0xa9c01081168067 0xec21988148077)) (q (w 0xb60038043005a 0x20c30c814d02d9 0xee3278379058e 0x24449802f0085) (w 0x172004c007005a 0x155412a82ed0136 0x32016c39b03b2 0xac00483f3002e)))) (q (q (q (w 0x102006c0070002 0x158428d816102ae 0x16341ab8ae109fa 0x140c28281c71152) (w 0x3540d481bf00ca 0x272c2d8857f07ee 0x169444f893f11ba 0xfcc00b80e3001a)) (q (w 0xbe000802b0012 0x1dc05f808d0b19 0x1cb42fe83c9064a 0xbc35485c30966) (w 0x4c407187970332 0xfcc00b8893028e 0xfda017c02b0012 0xf649f88dd0926))) (q (q (w 0x1af404382210fcd 0x9a41fd86f70046 0x12f41cd804b0baa 0x18ac29c8a470d86) (w 0x1bc05783468047 0xdcc0e180310a36 0xd5c2dd81cf028a 0x400483f3064a)) (q (w 0x22a428280228063 0x22bc0bf81b30062 0xf240cf80111092 0x3042fe872d164a) (w 0x4dc1df803d0d52 0x224c0068147113e 0x241f980170eee 0x77a018c0010056))))))) (q (q (q (q (q (w 0xc43cb82fd001e 0xf2439685fd064a 0xf43548b250182 0x3401783bf0eee) (w 0x224c4128137113e 0xac1f98017028e 0x4dc22880010012 0xac1f98017028e)) (q (w 0x2504013400d8012 0x4c41df877711da 0x221443181ad0f2e 0x51c09b8893001a) (w 0xac00483f3002e 0xea007c427001b 0x12f4282802d0382 0xbac1968032804f))) (q (q (w 0x123c4d3852f004e 0x236435f86fb0916 0x16c02c87970c72 0x1a2c348898f129a) (w 0x18cc49081790d2a 0x22141f0811511b6 0x209442488af001e 0x67409b83bf0c06)) (q (w 0x1ddc0a381530e5a 0x1ec44f85390036 0x241f98017001a 0x5c43180010056) (w 0x26015800907e6 0x1bec0c380ad0ba9 0x1a444c7839b0d7e 0x12f452388ed0d86)))) (q (q (q (w 0xa52006c5390a0a 0x1c00480370d1a 0x1aa42298730801f 0x35406681a90026) (w 0x59c071800d02e2 0xd445185050df2 0x10b400780a91112 0x2401b868d1052)) (q (w 0xf1a006c001000e 0x844eb805f0372 0xf8401a85050df2 0x1a3445185391112) (w 0x10b400780a9006e 0x3400080070012 0x2401b868d112e 0x1c433800d800e))) (q (q (w 0x4e0008024801f 0x167401c8107003d 0x216a00bc0090c02 0x56200fc001001a) (w 0xc354858708a6 0x217c4328767022a 0x20543a2885910ae 0x140c300800d0042)) (q (w 0x2421180050d1a 0x7c00780170026 0x3c300800a8007 0x2152005c0010012) (w 0x1aa2001c00d0006 0x4c422982d3007a 0x24300878b02b2 0x219442d80210e8a))))) (q (q (q (q (w 0x216400780030016 0x61a009c001001a 0x28bc35489d911ba 0x1c7c524802d08a6) (w 0x140c30081670276 0x12f451188150d1a 0x216c004801510ba 0x664007800b10ca)) (q (w 0x216401087450026 0x8a00bc001001a 0x11ec35483790b86 0x1d9c274803d090a) (w 0x664008801705a6 0x217c4328a230026 0x1d1442c885d10b6 0x340108015102a))) (q (q (w 0x14004868d0a06 0x400780030016 0x7424580268007 0x1d7c49086390d7e) (w 0x1a4407c80190c66 0x236c1f086950d16 0x21541698767033a 0x4bc38f878b02fa)) (q (w 0x10d400d84bd0a72 0x20ac28281530052 0x2174069885b10be 0x54433874510ae) (w 0x10fc21484a90042 0x1c00080090006 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h20 h28 h36 h44 h46 h56 h58 h59 h64 h80 h91 h96 h108 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722680 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4041,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u108 Z2158 108),(R u96 Z3297 96)⟩,⟨⟨Z247,Z4127,Z247,Z247⟩,(R u28 Z1302 28),Z2389,Z3665⟩,⟨Z502,Z1599,Z2646,Z3881⟩,⟨Z747,(R u101 Z1892 101),(R u57 Z2925 57),(R Z3963 u20 20)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4059 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1082 21),(R u108 Z2251 108),Z3335⟩,⟨⟨Z332,Z4146,Z332,Z332⟩,(R Z1367 u59 59),Z2427,Z3724⟩,⟨Z539,(R u37 (R u1 Z1678 1) 37),(R Z2694 u120 120),Z3907⟩,⟨Z792,(R u101 Z1939 101),(R u121 Z3028 121),Z3983⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4090,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1157 85),(R u108 Z2267 108),Z3489⟩,⟨Z406,Z1500,(R u121 Z2516 121),Z3782⟩,⟨(R Z587 u44 44),Z1760,(R u56 Z2768 56),Z3926⟩,⟨Z920,(R u101 Z1997 101),(R u121 Z3138 121),Z4003⟩⟩,⟨⟨⟨Z173,(R Z4109 u36 36),Z173,Z173⟩,(R u96 Z1219 96),(R u101 Z2322 101),Z3572⟩,⟨Z475,Z1543,Z2600,Z3859⟩,⟨(R Z668 u69 69),Z1813,Z2850,Z3944⟩,⟨Z969,(R u57 Z2067 57),(R Z3210 u122 122),(R Z4023 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4045,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1064 85),(R (R Z2191 u44 44) u59 59),(R u96 Z3306 96)⟩,⟨⟨Z284,Z4132,Z284,Z284⟩,Z1322,Z2394,Z3674⟩,⟨Z507,(R u96 Z1641 96),(R u56 Z2652 56),Z3886⟩,⟨Z767,(R u101 Z1898 101),(R u121 Z2935 121),Z3968⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4064 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1104 85),(R u108 Z2255 108),Z3352⟩,⟨⟨Z344,Z4151,Z344,Z344⟩,(R u28 Z1410 28),Z2435,Z3759⟩,⟨Z547,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3911⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1959 37),Z3052,Z3990⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4097,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1168 85),(R u108 Z2271 108),Z3517⟩,⟨(R u65 Z440 65),(R Z1521 u32 32),(R Z2562 u58 58),Z3789⟩,⟨(R (R Z612 u80 80) u92 92),Z1765,(R Z2801 u120 120),Z3930⟩,⟨Z925,Z2011,Z3155,Z4008⟩⟩,⟨⟨⟨Z177,Z4114,Z177,Z177⟩,(R Z1231 u120 120),Z2374,Z3598⟩,⟨Z480,Z1566,(R Z2619 u59 59),Z3863⟩,⟨Z677,(R u108 Z1853 108),(R u56 Z2860 56),Z3950⟩,⟨(R Z988 u91 91),(R u57 Z2080 57),(R (R Z3234 u59 59) u64 64),(R Z4027 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4051 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1069 85),(R Z2196 u59 59),Z3318⟩,⟨⟨Z289,Z4136,Z289,Z289⟩,(R (R Z1338 u92 92) u122 122),Z2401,Z3712⟩,⟨Z519,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2677,Z3898⟩,⟨(R Z774 u80 80),(R u37 Z1908 37),(R u121 Z2940 121),Z3972⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1109 85),(R u108 Z2259 108),Z3424⟩,⟨⟨Z353,Z4157,Z353,Z353⟩,(R u85 Z1481 85),(R (R Z2460 u44 44) u64 64),Z3763⟩,⟨(R Z562 u91 91),(R Z1734 u36 36),(R u101 (R u85 Z2742 85) 101),Z3917⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1970 37),Z3105,Z3995⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4101,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1180,(R u108 Z2275 108),Z3525⟩,⟨(R u65 Z450 65),Z1532,(R Z2567 u58 58),Z3828⟩,⟨Z645,(R Z1787 u36 36),(R u56 Z2811 56),Z3934⟩,⟨Z930,(R u56 Z2027 56),(R (R (R Z3181 u46 46) u58 58) u64 64),Z4014⟩⟩,⟨⟨⟨Z182,Z4118,Z182,Z182⟩,(R u121 Z1268 121),Z2379,Z3632⟩,⟨Z492,Z1572,Z2636,Z3873⟩,⟨(R Z696 u46 46),(R u108 Z1862 108),(R u56 Z2871 56),Z3954⟩,⟨Z1027,Z2112,Z3258,(R Z4032 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4055 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1077 21),(R u108 Z2205 108),Z3327⟩,⟨⟨Z300,Z4141,Z300,Z300⟩,(R u28 Z1349 28),Z2420,Z3718⟩,⟨Z529,Z1659,Z2687,(R Z3902 u91 91)⟩,⟨Z784,(R u101 Z1935 101),(R u121 Z2944 121),Z3979⟩⟩,⟨⟨⟨Z87,Z4086,Z87,Z87⟩,(R u21 Z1133 21),(R u108 Z2263 108),Z3458⟩,⟨⟨Z402,Z4161,Z402,Z402⟩,(R u85 Z1488 85),(R Z2485 u80 80),Z3775⟩,⟨Z566,Z1754,(R u56 Z2764 56),Z3921⟩,⟨Z883,(R u101 Z1987 101),(R u57 Z3117 57),Z3999⟩⟩,⟨⟨⟨Z146,(R Z4105 u36 36),Z146,Z146⟩,(R (R Z1203 u20 20) u32 32),(R u101 Z2304 101),Z3551⟩,⟨Z466,(R u96 Z1539 96),(R Z2591 u122 122),Z3835⟩,⟨Z656,Z1800,(R u56 Z2815 56),Z3939⟩,⟨Z954,(R Z2058 u120 120),(R Z3205 u122 122),(R (R Z4018 u20 20) u91 91)⟩⟩,⟨⟨⟨Z186,Z4123,Z186,Z186⟩,Z1288,Z2385,Z3645⟩,⟨Z498,(R u96 Z1587 96),Z2642,Z3877⟩,⟨(R Z720 u80 80),(R u37 (R Z1888 u5 5) 37),(R (R u56 Z2884 56) u64 64),Z3959⟩,⟨(R Z1037 u92 92),(R (R Z2141 u44 44) u58 58),Z3262,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4042,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1060 85),(R Z2168 u122 122),(R u96 Z3300 96)⟩,⟨⟨Z261,Z4128,Z261,Z261⟩,Z1305,Z2390,Z3666⟩,⟨Z503,(R Z1605 u91 91),Z2647,Z3882⟩,⟨Z749,(R u101 Z1894 101),(R u57 Z2926 57),Z3964⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4060 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1085 21),(R u108 Z2252 108),Z3337⟩,⟨⟨Z333,Z4147,Z333,Z333⟩,(R u28 Z1397 28),Z2428,Z3752⟩,⟨Z542,(R u101 (R u65 Z1692 65) 101),(R Z2696 u120 120),Z3908⟩,⟨Z795,(R u101 Z1940 101),(R u121 Z3036 121),Z3984⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4092,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1159 85),(R u108 Z2268 108),Z3491⟩,⟨(R u1 Z408 1),Z1510,Z2537,Z3784⟩,⟨(R u108 Z595 108),Z1761,Z2770,Z3927⟩,⟨Z922,(R u101 Z1998 101),(R u121 Z3143 121),Z4004⟩⟩,⟨⟨⟨Z174,(R Z4111 u36 36),Z174,Z174⟩,Z1220,Z2325,Z3578⟩,⟨Z477,Z1544,(R Z2615 u59 59),Z3860⟩,⟨(R Z669 u69 69),Z1814,Z2852,(R Z3945 u91 91)⟩,⟨Z972,(R u57 Z2070 57),Z3211,(R Z4024 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4047,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1065 85),(R (R Z2193 u44 44) u59 59),(R u96 Z3309 96)⟩,⟨⟨Z285,Z4133,Z285,Z285⟩,Z1331,Z2395,Z3707⟩,⟨Z510,(R u96 Z1647 96),(R u56 Z2658 56),Z3895⟩,⟨(R Z771 u80 80),(R u101 Z1901 101),(R u121 Z2936 121),(R Z3969 u36 36)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4079 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1106 85),(R u108 Z2256 108),Z3380⟩,⟨⟨Z346,Z4152,Z346,Z346⟩,(R (R u28 (R Z1415 u20 20) 28) u32 32),Z2444,Z3760⟩,⟨Z551,Z1712,(R u37 (R u21 Z2719 21) 37),Z3913⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1960 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3991⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4098,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1169 85),(R u108 Z2272 108),Z3519⟩,⟨(R u65 Z441 65),(R u96 Z1527 96),(R Z2563 u58 58),Z3823⟩,⟨Z618,Z1782,(R Z2802 u120 120),Z3931⟩,⟨Z926,(R u56 Z2019 56),Z3158,Z4011⟩⟩,⟨⟨⟨Z179,Z4115,Z179,Z179⟩,Z1235,Z2375,Z3611⟩,⟨Z486,Z1569,Z2621,Z3864⟩,⟨Z683,(R u108 Z1855 108),(R u56 Z2862 56),Z3951⟩,⟨Z1016,(R u121 Z2100 121),(R (R Z3236 u59 59) u64 64),(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4052 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1073 85),(R u108 Z2198 108),Z3319⟩,⟨⟨(R Z294 u69 69),Z4138,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R Z1340 u92 92) u122 122),Z2406,Z3713⟩,⟨Z520,(R u96 (R Z1656 u80 80) 96),Z2681,Z3899⟩,⟨(R Z775 u80 80),(R u37 Z1911 37),(R u121 Z2941 121),Z3973⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),(R u108 Z2260 108),Z3433⟩,⟨⟨Z385,Z4158,Z385,Z385⟩,(R u85 Z1482 85),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3764⟩,⟨(R Z563 u91 91),(R Z1735 u36 36),(R u101 (R u85 Z2745 85) 101),Z3918⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1972 37),(R u57 Z3106 57),Z3996⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4102,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,Z2276,Z3533⟩,⟨Z455,Z1533,Z2586,Z3829⟩,⟨Z647,(R Z1788 u36 36),(R u56 Z2812 56),Z3935⟩,⟨Z932,(R u56 Z2031 56),(R (R Z3183 u46 46) u58 58),Z4015⟩⟩,⟨⟨⟨Z183,Z4119,Z183,Z183⟩,(R u121 Z1271 121),Z2381,Z3635⟩,⟨Z495,(R Z1574 u32 32),Z2639,Z3874⟩,⟨(R Z697 u46 46),Z1867,(R (R u56 Z2880 56) u64 64),Z3955⟩,⟨Z1028,Z2117,Z3259,(R Z4033 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4056 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1078 21),Z2214,Z3328⟩,⟨⟨Z308,Z4142,Z308,Z308⟩,Z1352,Z2421,Z3719⟩,⟨Z531,(R u37 (R u1 Z1666 1) 37),Z2688,Z3904⟩,⟨Z786,(R u101 Z1936 101),(R (R u121 Z2945 121) u122 122),Z3980⟩⟩,⟨⟨⟨Z88,Z4087,Z88,Z88⟩,(R u21 Z1144 21),(R u108 Z2264 108),Z3467⟩,⟨⟨(R Z403 u80 80),Z4165,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u85 Z1490 85),Z2488,Z3776⟩,⟨(R u28 Z568 28),Z1755,(R u56 Z2765 56),(R Z3922 u20 20)⟩,⟨Z901,(R u101 Z1988 101),(R u57 Z3118 57),Z4000⟩⟩,⟨⟨⟨Z152,(R Z4106 u36 36),Z152,Z152⟩,(R u96 Z1213 96),(R u101 Z2311 101),Z3566⟩,⟨Z469,(R u96 Z1540 96),(R Z2592 u122 122),Z3840⟩,⟨Z657,Z1801,Z2823,Z3940⟩,⟨Z956,(R Z2062 u120 120),(R Z3206 u122 122),(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z187,Z4124,Z187,Z187⟩,Z1294,Z2386,Z3651⟩,⟨Z499,(R u96 Z1588 96),Z2643,Z3878⟩,⟨(R Z721 u80 80),(R u101 Z1889 101),(R (R u56 Z2885 56) u64 64),Z3960⟩,⟨(R Z1039 u92 92),(R (R Z2142 u46 46) u58 58),Z3263,(R Z4038 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4043,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1061 85),Z2170,Z3302⟩,⟨⟨Z262,Z4130,Z262,Z262⟩,(R Z1313 u58 58),Z2391,Z3668⟩,⟨Z504,(R u96 Z1634 96),(R u56 Z2648 56),Z3883⟩,⟨Z750,(R u101 Z1895 101),(R u57 Z2928 57),(R Z3965 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4062 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1102,(R u108 Z2253 108),Z3339⟩,⟨⟨Z334,Z4148,Z334,Z334⟩,(R u28 Z1398 28),Z2429,Z3756⟩,⟨Z543,(R u101 (R u65 Z1698 65) 101),Z2700,Z3909⟩,⟨(R Z798 u32 32),(R u101 Z1941 101),(R u121 Z3037 121),(R Z3985 u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4093,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),(R u108 Z2269 108),Z3496⟩,⟨(R u65 Z434 65),Z1519,Z2541,Z3786⟩,⟨(R u108 Z600 108),Z1762,Z2771,(R Z3928 u36 36)⟩,⟨Z923,(R u101 Z1999 101),(R u121 Z3144 121),Z4006⟩⟩,⟨⟨⟨Z175,(R Z4112 u36 36),Z175,Z175⟩,(R u96 Z1222 96),Z2365,Z3579⟩,⟨Z478,Z1545,(R Z2616 u59 59),Z3861⟩,⟨(R Z670 u69 69),(R u108 Z1846 108),(R Z2855 u120 120),Z3947⟩,⟨Z981,(R u57 Z2074 57),(R (R Z3232 u59 59) u64 64),(R Z4025 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4048,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1066 85),(R (R Z2194 u44 44) u59 59),(R Z3311 u120 120)⟩,⟨⟨Z287,Z4134,Z287,Z287⟩,(R (R Z1336 u92 92) u122 122),Z2399,Z3708⟩,⟨Z512,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2675,Z3896⟩,⟨(R Z772 u80 80),(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),Z3970⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4080 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1107 85),(R u108 Z2257 108),Z3385⟩,⟨⟨(R Z349 u69 69),Z4153,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1449 21),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3761⟩,⟨Z556,Z1729,(R u37 (R u21 Z2720 21) 37),Z3915⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1961 37),(R u108 Z3095 108),(R Z3993 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4099,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1170 85),(R u108 Z2273 108),Z3521⟩,⟨(R u65 Z443 65),(R u96 Z1529 96),(R Z2565 u58 58),Z3826⟩,⟨Z619,Z1783,(R Z2803 u120 120),Z3932⟩,⟨Z927,(R u56 Z2025 56),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4012⟩⟩,⟨⟨⟨Z180,Z4116,Z180,Z180⟩,(R u57 Z1239 57),Z2377,Z3613⟩,⟨Z488,Z1570,Z2630,Z3866⟩,⟨Z692,(R u108 Z1859 108),(R u56 Z2865 56),Z3952⟩,⟨Z1018,(R u121 Z2102 121),(R Z3237 u59 59),(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4053 u36 36) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u108 Z2201 108),Z3321⟩,⟨⟨(R Z296 u69 69),Z4139,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u28 Z1346 28),Z2416,Z3715⟩,⟨Z522,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2682,(R Z3900 u20 20)⟩,⟨Z781,(R Z1931 u46 46),(R u121 Z2942 121),Z3976⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),(R u108 Z2261 108),Z3439⟩,⟨⟨(R Z400 u80 80),Z4159,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1484 85),(R u108 Z2462 108),Z3769⟩,⟨(R Z564 u91 91),Z1750,(R u101 (R u85 Z2746 85) 101),Z3919⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1985 101),(R u57 Z3111 57),Z3997⟩⟩,⟨⟨⟨Z139,(R Z4103 u36 36),Z139,Z139⟩,(R u56 Z1192 56),(R u37 Z2290 37),Z3539⟩,⟨Z459,(R u96 Z1537 96),(R Z2588 u122 122),Z3830⟩,⟨Z648,Z1797,(R u56 Z2813 56),Z3937⟩,⟨Z934,Z2044,(R (R (R Z3184 u46 46) u58 58) u64 64),Z4016⟩⟩,⟨⟨⟨Z184,Z4121,Z184,Z184⟩,(R u121 Z1280 121),Z2382,Z3641⟩,⟨Z496,(R u96 Z1582 96),Z2640,Z3875⟩,⟨Z703,(R u37 Z1873 37),(R (R u56 Z2881 56) u64 64),Z3956⟩,⟨Z1031,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3260,(R Z4034 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4057 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1080 21),Z2222,Z3331⟩,⟨⟨(R Z323 u5 5),Z4143,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1353,Z2424,Z3721⟩,⟨Z532,(R u37 (R u1 Z1672 1) 37),Z2689,Z3905⟩,⟨Z788,(R u101 Z1937 101),(R u121 Z3026 121),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4088,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1154,(R u108 Z2265 108),Z3475⟩,⟨⟨(R Z404 u80 80),Z4166,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1493 85),(R u57 Z2490 57),Z3778⟩,⟨(R u28 Z571 28),Z1756,(R u56 Z2766 56),Z3923⟩,⟨(R Z904 u20 20),(R u101 Z1995 101),(R u121 Z3132 121),Z4001⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4107 u36 36),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1214,(R u101 Z2317 101),Z3569⟩,⟨Z472,(R u96 Z1541 96),(R Z2593 u122 122),Z3854⟩,⟨Z660,Z1808,Z2824,Z3942⟩,⟨(R Z959 u20 20),(R Z2063 u120 120),(R Z3207 u122 122),(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z190,Z4125,Z190,Z190⟩,(R u28 Z1299 28),Z2387,Z3661⟩,⟨Z500,(R u96 Z1589 96),Z2644,Z3879⟩,⟨(R Z723 u80 80),(R u101 Z1890 101),(R u57 Z2923 57),Z3961⟩,⟨(R Z1040 u92 92),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3291,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4044,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1062 85),Z2181,(R u96 Z3303 96)⟩,⟨⟨(R Z270 u5 5),Z4131,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1319,Z2392,Z3670⟩,⟨Z505,(R u96 Z1636 96),Z2649,Z3885⟩,⟨Z761,(R u101 Z1896 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3967⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4063 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1103 85),(R u108 Z2254 108),Z3341⟩,⟨⟨Z343,Z4149,Z343,Z343⟩,(R u28 Z1404 28),Z2430,Z3758⟩,⟨Z545,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z3910⟩,⟨Z830,Z1957,(R u121 Z3039 121),(R Z3986 u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4094,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),(R u108 Z2270 108),Z3501⟩,⟨(R u65 Z437 65),Z1520,Z2547,Z3787⟩,⟨(R u108 Z606 108),Z1763,Z2797,Z3929⟩,⟨Z924,(R u101 Z2000 101),(R u121 Z3150 121),Z4007⟩⟩,⟨⟨⟨Z176,(R Z4113 u36 36),Z176,Z176⟩,(R u96 Z1225 96),Z2369,Z3583⟩,⟨Z479,Z1553,(R Z2618 u59 59),Z3862⟩,⟨Z671,(R u108 Z1852 108),(R Z2856 u120 120),(R Z3949 u36 36)⟩,⟨(R Z983 u91 91),(R u57 Z2076 57),(R (R Z3233 u59 59) u64 64),(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4049,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1068 85),(R (R Z2195 u44 44) u59 59),Z3317⟩,⟨⟨Z288,Z4135,Z288,Z288⟩,(R (R Z1337 u92 92) u122 122),Z2400,Z3710⟩,⟨Z518,(R u96 (R Z1654 u92 92) 96),Z2676,Z3897⟩,⟨(R Z773 u80 80),(R u37 Z1906 37),(R u121 Z2939 121),Z3971⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4081,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1108 85),(R u108 Z2258 108),Z3412⟩,⟨⟨(R Z352 u69 69),Z4156,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1456 21),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3762⟩,⟨(R Z561 u91 91),Z1732,(R u101 (R u85 Z2736 85) 101),Z3916⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1969 37),(R (R Z3100 u92 92) u122 122),(R Z3994 u36 36)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4100,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1171 85),(R u108 Z2274 108),Z3524⟩,⟨(R u65 Z449 65),(R u96 Z1530 96),(R Z2566 u58 58),Z3827⟩,⟨(R Z644 u5 5),Z1785,Z2806,Z3933⟩,⟨Z929,Z2026,(R (R Z3180 u58 58) u64 64),Z4013⟩⟩,⟨⟨⟨Z181,Z4117,Z181,Z181⟩,(R u57 Z1248 57),Z2378,Z3620⟩,⟨Z491,Z1571,Z2632,Z3868⟩,⟨(R Z694 u46 46),(R u108 Z1861 108),(R u56 Z2866 56),Z3953⟩,⟨Z1022,(R u121 Z2106 121),Z3247,(R Z4031 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4054 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R u108 Z2203 108),Z3322⟩,⟨⟨(R Z298 u69 69),Z4140,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u28 Z1347 28),Z2418,Z3716⟩,⟨Z528,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2683,Z3901⟩,⟨Z782,(R u101 Z1934 101),(R u121 Z2943 121),Z3978⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,(R u108 Z2262 108),Z3446⟩,⟨⟨(R Z401 u80 80),Z4160,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u85 Z1487 85),(R u108 Z2467 108),Z3773⟩,⟨Z565,Z1752,Z2753,Z3920⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1986 101),(R u57 Z3112 57),Z3998⟩⟩,⟨⟨⟨Z141,(R Z4104 u36 36),Z141,Z141⟩,(R u56 Z1198 56),(R u37 Z2294 37),Z3546⟩,⟨Z463,(R u96 Z1538 96),(R Z2589 u122 122),Z3833⟩,⟨Z650,Z1799,(R u56 Z2814 56),Z3938⟩,⟨Z936,Z2050,Z3198,(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z185,Z4122,Z185,Z185⟩,(R Z1282 u91 91),Z2383,Z3644⟩,⟨Z497,(R u96 Z1583 96),Z2641,Z3876⟩,⟨(R Z718 u80 80),(R u37 Z1878 37),(R (R u56 Z2883 56) u64 64),Z3958⟩,⟨(R Z1036 u92 92),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3261,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4058 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1081 21),(R u108 Z2250 108),Z3333⟩,⟨⟨Z331,Z4145,Z331,Z331⟩,Z1358,Z2425,Z3722⟩,⟨Z533,(R u37 (R u1 Z1677 1) 37),Z2693,(R Z3906 u36 36)⟩,⟨Z790,(R u101 Z1938 101),(R u121 Z3027 121),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4089,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),(R u108 Z2266 108),Z3488⟩,⟨⟨(R Z405 u80 80),Z4167,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1496,Z2511,Z3780⟩,⟨(R u28 Z577 28),Z1758,(R u56 Z2767 56),(R Z3924 u91 91)⟩,⟨(R Z906 u20 20),(R u101 Z1996 101),(R u121 Z3137 121),Z4002⟩⟩,⟨⟨⟨Z172,(R Z4108 u36 36),Z172,Z172⟩,(R u96 Z1216 96),(R u101 Z2320 101),Z3570⟩,⟨Z474,(R u96 Z1542 96),Z2594,Z3858⟩,⟨(R Z666 u69 69),Z1811,Z2849,(R Z3943 u20 20)⟩,⟨Z968,Z2064,(R Z3209 u122 122),(R (R Z4022 u20 20) u36 36)⟩⟩,⟨⟨⟨Z191,Z4126,Z191,Z191⟩,(R u28 Z1300 28),Z2388,Z3663⟩,⟨Z501,Z1595,Z2645,Z3880⟩,⟨Z724,(R u101 Z1891 101),(R u57 Z2924 57),Z3962⟩,⟨(R Z1041 u92 92),(R u108 Z2156 108),(R u96 Z3294 96),Z4040⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
