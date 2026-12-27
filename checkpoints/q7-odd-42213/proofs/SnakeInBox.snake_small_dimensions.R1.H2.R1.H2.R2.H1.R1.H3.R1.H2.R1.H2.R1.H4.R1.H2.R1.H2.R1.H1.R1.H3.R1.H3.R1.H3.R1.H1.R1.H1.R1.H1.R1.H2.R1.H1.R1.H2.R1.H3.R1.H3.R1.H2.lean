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
private def s2720464 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14228455508) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289445) (lf 123159329734800) (lf 1720444884831944766)) (node (node (lf 112711552966797) (lf 139652339056726) (lf 112711552966797) (lf 112711552966797)) (lf 797232803100295312) (lf 139103053652125) (lf 3350935)) (node (lf 1237015) (lf 139100905971885) (lf 1892455) (lf 3482023)) (node (lf 52231030448159) (lf 127008023044231) (lf 140203773452495) (lf 10201530392))) (node (node (node (lf 10000343173) (lf 125356405981236) (lf 10000343173) (lf 10000343173)) (lf 1925307) (lf 1531270608053633044) (lf 3162371)) (node (node (lf 26940249612297) (lf 1925240) (lf 26940249612297) (lf 26940249612297)) (lf 103915996881045) (lf 69825364451415) (lf 3342667)) (node (lf 118208171548823) (lf 140200551866527) (lf 1908841) (lf 3375485)) (node (lf 53328528793625) (lf 1925327) (lf 1007699) (lf 138548935098396))) (node (node (node (lf 10134560903) (lf 983094) (lf 10134560903) (lf 10134560903)) (lf 12684992653) (lf 14967038103) (lf 3211529)) (node (lf 15944596496403) (lf 1531963) (lf 122609976598687) (lf 3440987)) (node (lf 50029859676187) (lf 680003) (lf 909419) (lf 86871082516496)) (node (lf 55528894341157) (lf 1695823) (lf 17114783975) (lf 1376291))) (node (node (node (lf 9739988966106397196292) (lf 17047249022) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11745419407) (lf 14967087323) (lf 3227941)) (node (lf 117108257235091) (lf 68723570810909) (lf 6913040483) (lf 3424613)) (node (lf 33537319477269) (lf 125908377182341) (lf 139104127590605) (lf 85772107743256)) (node (lf 56628003266567) (lf 14966972559) (lf 68727732019261) (lf 15302156388)))) (node (node (node (node (lf 1597573) (lf 15436415078) (lf 1597573) (lf 1597573)) (lf 1044931881915957412) (lf 5704933395) (lf 141304358756543)) (node (node (lf 1171471) (lf 15772418144) (lf 1171471) (lf 1171471)) (lf 3959873587) (lf 9298167940976811278492) (lf 3162439)) (node (lf 30238650343447) (lf 1564735) (lf 13208337187768711561254) (lf 3424627)) (node (lf 87421577519247) (lf 4765294601) (lf 1144045712696983726) (lf 10940022812))) (node (node (node (lf 13221601413) (lf 12080578612) (lf 13221601413) (lf 13221601413)) (lf 4094042157) (lf 14832803989) (lf 3252619)) (node (node (lf 936845489248256140) (lf 17047576702) (lf 936845489248256140) (lf 936845489248256140)) (lf 846776247694688404) (lf 52232641437727) (lf 3391829)) (node (lf 711652314142883974) (lf 17248542909) (lf 8121032807) (lf 3473789)) (node (lf 53328528777233) (lf 1679437) (lf 1666398938913718322) (lf 11275583518))) (node (node (node (lf 11208351879) (lf 14228676692) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 15101255893) (lf 3227925)) (node (lf 15944596496389) (lf 16845873339) (lf 8265145767599913156766) (lf 3375457)) (node (lf 120407194837147) (lf 1728707) (lf 1958123) (lf 98965710602256)) (node (lf 99517413531813) (lf 7449731143) (lf 2056315) (lf 442403))) (node (node (node (lf 84122371432581) (lf 126458065109076) (lf 84122371432581) (lf 84122371432581)) (lf 16040452239) (lf 9224371956933029675162) (lf 3162411)) (node (lf 86321931657349) (lf 12685107357) (lf 1876069) (lf 3359079)) (node (lf 103914386186389) (lf 1630279) (lf 1135037413930598572) (lf 11275534360)) (node (lf 96218610196615) (lf 6510223439) (lf 1711436586065690684) (lf 1335403)))) (node (node (node (node (lf 1335443) (lf 16912810108) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 14698586323) (lf 9445881521099197104318)) (node (node (lf 113809185431687) (lf 15772450916) (lf 113809185431687) (lf 113809185431687)) (lf 12550824083) (lf 69825498701915) (lf 3424585)) (node (lf 47832446984211) (lf 69823216672815) (lf 131407277777063) (lf 3408249)) (node (lf 999886538786652302) (lf 1477237857751433224) (lf 7449944145) (lf 13087506460))) (node (node (node (lf 7231862348606289805445) (lf 1597494) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315365933) (lf 52232641470535) (lf 3391749)) (node (lf 1543675923) (lf 34638307680295) (lf 105785658228184424664121374) (lf 3539285)) (node (lf 10330320810210796666888) (lf 140750240579760) (lf 860261) (lf 3383707)) (node (lf 303139) (lf 14027432077) (lf 2023603) (lf 116558836432926))) (node (node (node (lf 13356032135) (lf 15302418532) (lf 13356032135) (lf 13356032135)) (lf 4228243495) (lf 15034138836) (lf 3473689)) (node (lf 29139004465157) (lf 16845856923) (lf 1585320401457250336) (lf 3490145)) (node (lf 837756402579759250) (lf 6778626117) (lf 8389501029) (lf 117657408552976)) (node (lf 125905424130181) (lf 100949364644900102929432590) (lf 8523833435) (lf 1597603))) (node (node (node (lf 756683911430455428) (lf 139652204838996) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288702993) (lf 139103053766813) (lf 3326251)) (node (lf 117108257235077) (lf 139100906021021) (lf 13134550210374361710628) (lf 3309933)) (node (lf 846763051944411276) (lf 5839052807) (lf 8523735143) (lf 13087473688)) (node (lf 783718705347707014) (lf 6510223437) (lf 1153060609606910140) (lf 16912449571)))) (node (node (node (node (lf 4630585349) (lf 13087703092) (lf 4630585349) (lf 4630585349)) (lf 1925293) (lf 8043744303020015894674) (lf 17249067261)) (node (node (lf 113810124955783) (lf 15772467302) (lf 113810124955783) (lf 113810124955783)) (lf 4094074901) (lf 53332690001951) (lf 3162443)) (node (lf 84022336846697872777953286) (lf 17114325179) (lf 8781695141208057757862) (lf 3506553)) (node (lf 18144022470681) (lf 1794253) (lf 1657385143260479536) (lf 125354795368476))) (node (node (node (lf 4764803079) (lf 15301640246) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 1540278906820018198) (lf 3514795)) (node (lf 14161191059) (lf 3691421721) (lf 140202699612375) (lf 3473751)) (node (lf 84122707067016) (lf 17181409456) (lf 15638249700) (lf 3506559)) (node (lf 1368227) (lf 15906611405) (lf 1859795) (lf 15771877406))) (node (node (node (lf 1677795335) (lf 1925315) (lf 1677795335) (lf 1677795335)) (lf 11879702695) (lf 15034122392) (lf 3522845)) (node (lf 83417800140907063963435012) (lf 68723570860085) (lf 193520556703776) (lf 3309923)) (node (lf 981886983952621714) (lf 97926681115943859833552900) (lf 8389500973) (lf 15771762704)) (node (lf 8412490009117514285188) (lf 14966972615) (lf 16980598971) (lf 14362632278))) (node (node (node (lf 95118293082253) (lf 14362173526) (lf 95118293082253) (lf 95118293082253)) (lf 11879686313) (lf 139103322218653) (lf 3506485)) (node (lf 117110136348821) (lf 12684992669) (lf 1062977070778040484) (lf 3375473)) (node (lf 990895282651824268) (lf 98531217821735768159698950) (lf 8523735087) (lf 125354526933016)) (node (lf 97318121824393) (lf 6510223377) (lf 2089087) (lf 12080971828))))) (node (node (node (node (node (lf 1106053) (lf 14362673238) (lf 1106053) (lf 1106053)) (lf 128104447385737) (lf 1728595) (lf 1720444884026638398)) (node (node (lf 774704907479523460) (lf 125359358771296) (lf 774704907479523460) (lf 774704907479523460)) (lf 1466419) (lf 9298167940976811344076) (lf 3547567)) (node (lf 30238247673875) (lf 139100905971869) (lf 61029808136231) (lf 3539313)) (node (lf 34636696870935) (lf 963883583311200390) (lf 140203773452463) (lf 138548666662936))) (node (node (node (lf 11074084997) (lf 126455917625396) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430754) (lf 186922681532436) (lf 3187075)) (node (node (lf 97316511015049) (lf 16912449643) (lf 97316511015049) (lf 97316511015049)) (lf 103366241173668) (lf 52232909938719) (lf 3391821)) (node (lf 118207768879239) (lf 140200551768223) (lf 7047274597) (lf 3391869)) (node (lf 53328528793617) (lf 1794243) (lf 1007667) (lf 139648446742556))) (node (node (node (lf 11208302727) (lf 16912449590) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 16577650887) (lf 3358995)) (node (lf 46730922074131) (lf 4228358203) (lf 140202699579551) (lf 3490139)) (node (lf 10404224882845128286226) (lf 811075) (lf 876643) (lf 9663963152)) (node (lf 55528894275589) (lf 6376005711) (lf 17114783959) (lf 1376419))) (node (node (node (lf 84122371432583) (lf 117661971955796) (lf 84122371432583) (lf 84122371432583)) (lf 16040452263) (lf 14832853147) (lf 3326245)) (node (lf 99516339626131) (lf 68723570745373) (lf 106993846205060452603936802) (lf 3457381)) (node (lf 10478020867438799962132) (lf 954875284410613892) (lf 139104127590573) (lf 86871619387416)) (node (lf 56628540137479) (lf 16040714383) (lf 208915598884972) (lf 15435874339)))) (node (node (node (node (lf 1204359) (lf 1376363) (lf 1204359) (lf 1204359)) (lf 1044928033423917192) (lf 6107619411) (lf 9445881521099734106334)) (node (node (lf 43432789811215) (lf 15033368672) (lf 43432789811215) (lf 43432789811215)) (lf 3691405331) (lf 9298167940976408625308) (lf 3227975)) (node (lf 47830836387863) (lf 69823216705591) (lf 13208364209916567142438) (lf 3506547)) (node (lf 105014032031895) (lf 1477237857751449668) (lf 1076488969238724782) (lf 11275567132))) (node (node (node (lf 11074183301) (lf 138550545711156) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 14295802005) (lf 3293443)) (node (node (lf 936845489248256136) (lf 16912449656) (lf 936845489248256136) (lf 936845489248256136)) (lf 103366241058964) (lf 69825364418591) (lf 3424597)) (node (lf 963857191810515078) (lf 17248542897) (lf 860263) (lf 3506557)) (node (lf 53328528744465) (lf 7315529805) (lf 2056439) (lf 98966650126366))) (node (node (node (lf 13355835527) (lf 14362894422) (lf 13355835527) (lf 13355835527)) (lf 3288719399) (lf 14430150809) (lf 3211543)) (node (lf 46731190542357) (lf 12819325083) (lf 1843297) (lf 3408225)) (node (lf 102814874558611) (lf 1859779) (lf 1925347) (lf 9664118800)) (node (lf 125905692598437) (lf 5302181903) (lf 8523849851) (lf 1335350))) (node (node (node (lf 92918464454789) (lf 15772319828) (lf 92918464454789) (lf 92918464454789)) (lf 8781505959783715618958) (lf 139103322218715) (lf 3195179)) (node (lf 99516339658901) (lf 16980091067) (lf 59930162520133) (lf 3424615)) (node (lf 121506572230797) (lf 5839118407) (lf 1067481769849749676) (lf 98966247473176)) (node (lf 127005338443943) (lf 663631) (lf 208915598770236) (lf 1925283)))) (node (node (node (node (lf 1597587) (lf 17047027838) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 14295916691) (lf 9445881518900173848766)) (node (node (lf 96217938927759) (lf 15301804132) (lf 96217938927759) (lf 96217938927759)) (lf 1482805) (lf 53332690034719) (lf 3457353)) (node (lf 47830836371463) (lf 69823216672799) (lf 131407143526599) (lf 3424633)) (node (lf 999903581552459926) (lf 12175328519692063703106) (lf 7315726385) (lf 116558702215196))) (node (node (node (lf 1105927) (lf 14227767350) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 52232641372183) (lf 3416479)) (node (lf 1812111379) (lf 34638307680279) (lf 140202833862871) (lf 3359063)) (node (lf 10268893333) (lf 17181425852) (lf 8121032805) (lf 3408255)) (node (lf 319523) (lf 14832738501) (lf 2056419) (lf 117658348077086))) (node (node (node (lf 7305658333200028598407) (lf 15436636262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3154436111) (lf 123159665344664) (lf 3522841)) (node (lf 46731190509573) (lf 9224227824150620029082) (lf 193520556818464) (lf 3514795)) (node (lf 981871590655615122) (lf 6778691653) (lf 7315693645) (lf 123154966773776)) (node (lf 99517413499013) (lf 14966989007) (lf 8523833403) (lf 14227767331))) (node (node (node (lf 15944059559941) (lf 123159664394326) (lf 15944059559941) (lf 15944059559941)) (lf 1369121227842879504) (lf 139103322218709) (lf 3211569)) (node (lf 117110136316053) (lf 12685058221) (lf 13134568226422339960868) (lf 3342701)) (node (lf 990878240020267148) (lf 6912794631) (lf 7449927759) (lf 116558433779736)) (node (lf 1035923583015338118) (lf 794705) (lf 1153060609606779068) (lf 16912769148)))) (node (node (node (node (lf 4630683653) (lf 116560312827956) (lf 4630683653) (lf 4630683653)) (lf 1433763) (lf 1744981) (lf 17249067233)) (node (node (lf 113811198828687) (lf 15436021862) (lf 113811198828687) (lf 113811198828687)) (lf 3557072917) (lf 69825498701903) (lf 3195211)) (node (lf 87421443301523) (lf 12819226783) (lf 9076843046387410583718) (lf 3539321)) (node (lf 18144022470673) (lf 1925325) (lf 1657385142991847472) (lf 126454307012636))) (node (node (node (lf 2617434119) (lf 15435874358) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 1540282755446259734) (lf 3547567)) (node (lf 10403111059) (lf 8120623157) (lf 122610245099679) (lf 3490135)) (node (lf 1269787) (lf 1597507) (lf 15638249640) (lf 3539327)) (node (lf 1466531) (lf 14832738445) (lf 1859763) (lf 10604183582))) (node (node (node (lf 1140924421) (lf 983107) (lf 1140924421) (lf 1140924421)) (lf 12819243183) (lf 6376087635) (lf 3522847)) (node (lf 83418980732527781374738436) (lf 68723570860061) (lf 17248821471) (lf 3342691)) (node (lf 1286173) (lf 125908377247941) (lf 68726792429645) (lf 9664659472)) (node (lf 8412526040113556504708) (lf 16040714439) (lf 17114816731) (lf 15033172003))) (node (node (node (lf 112710479126669) (lf 15772336214) (lf 112710479126669) (lf 112710479126669)) (lf 97318390276241) (lf 139103053717709) (lf 3522869)) (node (lf 117110136283269) (lf 16980091053) (lf 1044961022799544484) (lf 3408241)) (node (lf 1302559) (lf 127008023109831) (lf 69826438291535) (lf 126454038577176)) (node (lf 128104984289447) (lf 123709085573265) (lf 69826438225983) (lf 1376310))))) (node (node (node (node (node (lf 1204357) (lf 15033761888) (lf 1204357) (lf 1204357)) (lf 128104984289417) (lf 5839167571) (lf 141304358887647)) (node (node (lf 918828891648401540) (lf 126458870415456) (lf 918828891648401540) (lf 918828891648401540)) (lf 3691421747) (lf 8265136760400524181660) (lf 3178821)) (node (lf 47830433718291) (lf 139100905906333) (lf 13208364209916567371846) (lf 3359091)) (node (lf 86441664369572614550798358) (lf 1035941177349128326) (lf 131407143362735) (lf 139648178307096))) (node (node (node (lf 13221568645) (lf 12080472116) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 14295916693) (lf 3195139)) (node (node (lf 792713258540826760) (lf 16913358972) (lf 792713258540826760) (lf 792713258540826760)) (lf 103366241173652) (lf 69825364451359) (lf 3359055)) (node (lf 118208171532435) (lf 1144019321196232862) (lf 66527500755045) (lf 3416479)) (node (lf 18143888220177) (lf 1925339) (lf 811091) (lf 10603487262))) (node (node (node (lf 13355786375) (lf 17046683702) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 14430036119) (lf 3522835)) (node (lf 46731190509587) (lf 12819341499) (lf 140202699514015) (lf 3211615)) (node (lf 87421711769747) (lf 1614019) (lf 1007723) (lf 10939924496)) (node (lf 10773132750418740527108) (lf 7449747535) (lf 16577781975) (lf 12080021539))) (node (node (node (lf 92918464454791) (lf 123159530176596) (lf 92918464454791) (lf 92918464454791)) (lf 12819226767) (lf 14967070875) (lf 3211559)) (node (lf 117108525670547) (lf 11658617006051033448476) (lf 15504023779) (lf 3506533)) (node (lf 10478020867438799912972) (lf 1026932878448541828) (lf 130307497500845) (lf 10200834072)) (node (lf 10846928735012479320070) (lf 8781650092566125265038) (lf 1711436586065690684) (lf 15436374118)))) (node (node (node (node (lf 1335431) (lf 1925288) (lf 1335431) (lf 1335431)) (lf 1044931881915957384) (lf 5839151123) (lf 9445881521099734106302)) (node (node (lf 87420906365063) (lf 138553498501216) (lf 87420906365063) (lf 87420906365063)) (lf 12550840499) (lf 1826911) (lf 3375433)) (node (lf 30238247673863) (lf 69823216705567) (lf 131407277777123) (lf 3252619)) (node (lf 122606218043535) (lf 1477237857080344584) (lf 1144045712696787118) (lf 98966515908636))) (node (node (node (lf 13221666949) (lf 139650057355316) (lf 13221666949) (lf 13221666949)) (lf 3020201997) (lf 990909030104334484) (lf 3326211)) (node (node (lf 936845489248239752) (lf 17046683768) (lf 936845489248239752) (lf 936845489248239752)) (lf 4228309031) (lf 69825364353055) (lf 3473749)) (node (lf 1253401) (lf 17248526513) (lf 8121032807) (lf 3539325)) (node (lf 10625473221738958618640) (lf 7315497029) (lf 2023651) (lf 10603642910))) (node (node (node (lf 11208417415) (lf 15033172035) (lf 11208417415) (lf 11208417415)) (lf 4228259887) (lf 15101255833) (lf 3375385)) (node (lf 46730922074117) (lf 16845889723) (lf 53332689952801) (lf 3440993)) (node (lf 102815008776339) (lf 1613893) (lf 2056427) (lf 13087408144)) (node (lf 99517145063557) (lf 7449862223) (lf 8389615707) (lf 1597475))) (node (node (node (lf 92919001325701) (lf 14228062292) (lf 92919001325701) (lf 92919001325701)) (lf 1450033) (lf 139103053766869) (lf 3244331)) (node (lf 117108525703317) (lf 103916399665309) (lf 13134568226422340206660) (lf 3457383)) (node (lf 121506572181645) (lf 6912860231) (lf 1135037413930401964) (lf 10200989720)) (node (lf 127004935774343) (lf 6510223439) (lf 141304224653501) (lf 983075)))) (node (node (node (node (lf 873787397950718084) (lf 12080037940) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417379) (lf 14698602707) (lf 9408965512754617893054)) (node (node (lf 113810124972175) (lf 138553766936676) (lf 113810124972175) (lf 113810124972175)) (lf 33538661834773) (lf 53332690001999) (lf 3490121)) (node (lf 47832447049751) (lf 69823216607263) (lf 9076870068535266394310) (lf 3449251)) (node (lf 999903581552459918) (lf 1695949) (lf 7315529777) (lf 117658213859356))) (node (node (node (lf 1543577607) (lf 14362001462) (lf 1543577607) (lf 1543577607)) (lf 12685025453) (lf 1540282755446358086) (lf 3449251)) (node (lf 82814444134824463330082835) (lf 34638307581975) (lf 140202833862863) (lf 3408215)) (node (lf 10268893321) (lf 140750240579760) (lf 991337) (lf 3441023)) (node (lf 811043) (lf 15906480325) (lf 2056403) (lf 123155906297886))) (node (node (node (lf 1122313) (lf 1925187) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 14363033752) (lf 3293467)) (node (lf 46732801187861) (lf 1548349) (lf 1585320401457250336) (lf 3539297)) (node (lf 981886983952629915) (lf 5704818693) (lf 7315693613) (lf 125353990062096)) (node (lf 125906229502117) (lf 16040730831) (lf 17114833147) (lf 14228414548))) (node (node (node (lf 42333143965709) (lf 125358687682646) (lf 42333143965709) (lf 42333143965709)) (lf 11879702697) (lf 123709890928797) (lf 3326257)) (node (lf 99516339626117) (lf 12685058205) (lf 130307497435301) (lf 3309935)) (node (lf 990895282651873428) (lf 56630687948871) (lf 7449927727) (lf 117657945423896)) (node (lf 97318121824421) (lf 6510223377) (lf 1139548160517701820) (lf 17046683683)))) (node (node (node (node (lf 4630814725) (lf 117659824472116) (lf 4630814725) (lf 4630814725)) (lf 1532079) (lf 186922681647172) (lf 17249050849)) (node (node (lf 927837190414786694) (lf 138553901154406) (lf 927837190414786694) (lf 927837190414786694)) (lf 11363464594523139899412) (lf 53332689936415) (lf 3244363)) (node (lf 118207768879251) (lf 17114325167) (lf 9076870068535266164902) (lf 3187075)) (node (lf 53328528793629) (lf 1695939) (lf 1657384043480219696) (lf 15771861020))) (node (node (node (lf 4764917767) (lf 876598) (lf 4764917767) (lf 4764917767)) (lf 11611185293) (lf 14430134471) (lf 3383707)) (node (lf 7748434236364146507923) (lf 8120623129) (lf 140202699612319) (lf 3359067)) (node (lf 17044376608787) (lf 565315) (lf 1925227) (lf 83572547584016)) (node (lf 1859747) (lf 15906480269) (lf 1728691) (lf 138549069316126))) (node (node (node (lf 1677795333) (lf 1597560) (lf 1677795333) (lf 1677795333)) (lf 16040468655) (lf 8255168603) (lf 3326241)) (node (lf 86321931657363) (lf 33538661785629) (lf 17248821469) (lf 3375461)) (node (lf 33537319477275) (lf 117111747289221) (lf 68726792429613) (lf 138548129792016)) (node (lf 1368103) (lf 13893165199) (lf 17114816699) (lf 15033720928))) (node (node (node (lf 95118293049477) (lf 14362280022) (lf 95118293049477) (lf 95118293049477)) (lf 11879686289) (lf 121510330736797) (lf 3522871)) (node (lf 7822122132367603810436) (lf 16980091037) (lf 1062975421309026468) (lf 3441009)) (node (lf 34636831121431) (lf 118211393151111) (lf 69826438291503) (lf 10201423896)) (node (lf 128104447402121) (lf 123159329751244) (lf 1720444884832075870) (lf 1376323))))) (node (node (node (node (node (lf 1335429) (lf 15302197348) (lf 1335429) (lf 1335429)) (lf 792726454291169416) (lf 6107603027) (lf 141304358887615)) (node (node (lf 918828892453707908) (lf 15033262176) (lf 918828892453707908) (lf 918828892453707908)) (lf 3557187603) (lf 9298167940976811344028) (lf 3227973)) (node (lf 17044108140551) (lf 9298010295745849426076) (lf 13208364209916567371814) (lf 3391859)) (node (lf 86441664369572614550765582) (lf 5436399685) (lf 140203773255855) (lf 86871887822876))) (node (node (node (lf 10000375941) (lf 15772057652) (lf 10000375941) (lf 10000375941)) (lf 3288703013) (lf 14832804037) (lf 3227907)) (node (node (lf 936828446616682632) (lf 17046683755) (lf 936828446616682632) (lf 936828446616682632)) (lf 99517749035156) (lf 69825364418639) (lf 3375445)) (node (lf 118208171532423) (lf 12819341489) (lf 7047274597) (lf 3441021)) (node (lf 53328528777241) (lf 1053962173398220994) (lf 679987) (lf 10940039198))) (node (node (node (lf 10134610055) (lf 14227767363) (lf 10134610055) (lf 10134610055)) (lf 8707709976289488437388) (lf 9076798001593970114710) (lf 3178773)) (node (lf 46732801122323) (lf 12685107355) (lf 9371954918371161194702) (lf 3318163)) (node (lf 102815008792731) (lf 1630403) (lf 1941739) (lf 11275468816)) (node (lf 10773348923200854310916) (lf 6375989319) (lf 25233924200) (lf 12080930868))) (node (node (node (lf 92919001325703) (lf 125358553464916) (lf 92919001325703) (lf 92919001325703)) (lf 16040583343) (lf 16846119067) (lf 3227943)) (node (lf 117110136283283) (lf 12685107381) (lf 8634112179769926238370) (lf 3539301)) (node (lf 86322065875085) (lf 1026937276495052932) (lf 139104127393965) (lf 10939990040)) (node (lf 10847144907794593103878) (lf 1712209) (lf 208915598884924) (lf 1925155)))) (node (node (node (node (lf 1597575) (lf 1376376) (lf 1597575) (lf 1597575)) (lf 1044931881915941000) (lf 14430150867) (lf 9445881521099733975230)) (node (node (lf 96216999387271) (lf 139653010145376) (lf 96216999387271) (lf 96216999387271)) (lf 12148170899) (lf 53332690034775) (lf 3408201)) (node (lf 47832447000599) (lf 34638307647519) (lf 131407277777095) (lf 3375481)) (node (lf 855771350710796430) (lf 1477237857751449608) (lf 7449976913) (lf 10469425180))) (node (node (node (lf 13221798021) (lf 548918) (lf 13221798021) (lf 13221798021)) (lf 7315234853) (lf 1761367) (lf 3350935)) (node (node (lf 1204243) (lf 139654889193596) (lf 1204243) (lf 1204243)) (lf 4228309015) (lf 105784551419033653416149022) (lf 3490133)) (node (lf 18143619751945) (lf 12752224432) (lf 8121032805) (lf 3359103)) (node (lf 1335331) (lf 12249124497688531337228) (lf 2023635) (lf 13087522846))) (node (node (node (lf 13355901063) (lf 15033983072) (lf 13355901063) (lf 13355901063)) (lf 7449485359) (lf 15101239449) (lf 3408153)) (node (lf 46732801155093) (lf 12550824091) (lf 193520556818512) (lf 3473761)) (node (lf 120407194820755) (lf 5704884293) (lf 1941613) (lf 116557896908816)) (node (lf 125906229469349) (lf 7449731087) (lf 8389615675) (lf 1335363))) (node (node (node (lf 92919001391241) (lf 138552693194836) (lf 92919001391241) (lf 92919001391241)) (lf 3288719377) (lf 121510733455517) (lf 3309867)) (node (lf 99516071190661) (lf 139100906021045) (lf 13134568226422340206628) (lf 3506535)) (node (lf 121508719730829) (lf 6912925767) (lf 1957999) (lf 10201096216)) (node (lf 127005338427527) (lf 5436448785) (lf 1153060609606910172) (lf 1335416)))) (node (node (node (node (lf 1089541) (lf 12080144436) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 14430134419) (lf 141304359002337)) (node (node (lf 96217938911367) (lf 139653278580836) (lf 96217938911367) (lf 96217938911367)) (lf 4094074917) (lf 69825498701911) (lf 3539273)) (node (lf 47832446984199) (lf 12819325087) (lf 9076870068535266394278) (lf 3473785)) (node (lf 999903581552427150) (lf 1679555) (lf 1657385143260479568) (lf 123155772080156))) (node (node (node (lf 2617319431) (lf 15033172022) (lf 2617319431) (lf 2617319431)) (lf 11879686285) (lf 1540282755446358038) (lf 3482023)) (node (lf 10403094675) (lf 11437260579116744491030) (lf 140202833862815) (lf 3424599)) (node (lf 10268876937) (lf 17181425840) (lf 128108608659625) (lf 3473791)) (node (lf 1351843) (lf 13758931085) (lf 2056371) (lf 125354929586206))) (node (node (node (lf 1140924423) (lf 1597547) (lf 1140924423) (lf 1140924423)) (lf 7449600047) (lf 15034138776) (lf 3391773)) (node (lf 46732801122309) (lf 33539064504349) (lf 1585320401457250336) (lf 3228003)) (node (lf 981886983818403986) (lf 6778560517) (lf 8389501005) (lf 126453501706256)) (node (lf 125906229436549) (lf 14027448463) (lf 16980599003) (lf 14362001443))) (node (node (node (lf 86321394720901) (lf 126458199326806) (lf 86321394720901) (lf 86321394720901)) (lf 11879702673) (lf 139103322218701) (lf 3424565)) (node (lf 117108525670533) (lf 16980091061) (lf 1062977070778040516) (lf 3342703)) (node (lf 990895282651873420) (lf 56630687883271) (lf 8523735119) (lf 123155503644696)) (node (lf 92919941079177) (lf 663569) (lf 1153060608667254972) (lf 17046986878)))) (node (node (node (node (lf 78582687194285503361908741) (lf 123157382692916) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1925295) (lf 186922681647124) (lf 141304291885280)) (node (node (lf 927837191354310790) (lf 983147) (lf 927837191354310790) (lf 927837191354310790)) (lf 103915996995749) (lf 69825498701855) (lf 3293515)) (node (lf 87421443301511) (lf 17114325151) (lf 9076870067985174806694) (lf 3219847)) (node (lf 18144022437905) (lf 1794255) (lf 1007715) (lf 10469965852))) (node (node (node (lf 9597689991) (lf 1925174) (lf 9597689991) (lf 9597689991)) (lf 15906218149) (lf 14967038151) (lf 3178761)) (node (lf 1220629) (lf 8120606745) (lf 140202699579599) (lf 3391835)) (node (lf 32437673631771) (lf 581699) (lf 893035) (lf 85771570872336)) (node (lf 1351717) (lf 8707854109071898083468) (lf 1126035161941164210) (lf 139648580960286))) (node (node (node (lf 1677860873) (lf 16913031292) (lf 1677860873) (lf 1677860873)) (lf 12819226791) (lf 12765696389844703002650) (lf 3178789)) (node (lf 99516071190675) (lf 68723570810925) (lf 1859683) (lf 3391845)) (node (lf 33537051025429) (lf 125907840311429) (lf 110016824868412175078228012) (lf 139647641436176)) (node (lf 56628540203047) (lf 16040845519) (lf 2072701) (lf 15301640227))) (node (node (node (lf 112710479093893) (lf 138552827412566) (lf 112710479093893) (lf 112710479093893)) (lf 11879653521) (lf 139103053717661) (lf 3178813)) (node (lf 7822230220957683957892) (lf 103915996946589) (lf 1062977070777794724) (lf 3457393)) (node (lf 52229017165847) (lf 127007486173319) (lf 110621361574202983892762670) (lf 15771828248)) (node (lf 97318121808009) (lf 123159329751184) (lf 1720444884832075838) (lf 1597608))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ea458c36f0869 0x73415548b38a52 0x172c30048b581ea 0x10da45cc313116f) (w 0x168420e48bb880a 0x1c9c35688bd8bc6 0x1b8437186350c6e 0x15441a9853109e6)) (q (w 0xc6418e8222917f 0x230e2d086009183 0x1bec462c7250dbd 0x23261db8084918f) (w 0x1aca465c2f50549 0x233e34688cd8e62 0x1c8a468c49f1171 0x235636588d38e4a))) (q (q (w 0x2720fcc1f9065d 0x16ec28b48d784d2 0x15c42ff48d98b62 0x23762d3843691b7) (w 0x1cba46fc405083d 0x238e39088e18e62 0x172c25585e70c02 0x46c08f801491cb)) (q (w 0x101408a843891cf 0xc5c18d822291d3 0x23b6270850491d7 0x195e36587250cad) (w 0x23be39787310e1d 0x23c62ea86190be5 0x23ce35987310d4d 0x1c1631e87050b51)))) (q (q (q (w 0x63a47ac71f0d35 0x113c40248f7863e 0xbdc47848f99002 0x23f639886c891f7) (w 0x240626b88ff8e5e 0x22b2481c5290b35 0x1ae2482c8ab0c32 0x13c235cc6ed0e02)) (q (w 0x1c9435449078b4a 0x1aca485c6cb1213 0x1b2c26c48fd91fa 0x1b42486c6a90c66) (w 0x172c2fe46d18da6 0x1aae38a86aa921f 0x10d4488c5a10bf9 0x24562e585fe9227))) (q (q (w 0x88a48bc5d50be1 0x6dc0e481cf1122 0x246e39887209233 0x88a08cc64b0231) (w 0x3cc3c9464b8392 0x16c4152491d8f1a 0x248613c8222923f 0x248e40080f30ff1)) (q (w 0x21b2492c7310df1 0x1a7a493c82901e6 0x8441c9866f0d8e 0x24ae14782a49253) (w 0xf3c489492d81ce 0x72415543cb8796 0x244e17b85f2879f 0x19c2497c31f066d))))) (q (q (q (q (w 0x4e2338c2110c5e 0xc7c0cb493181ba 0x24d646083309267 0x88a49bc2f70392) (w 0x3b440d49398bb2 0x180a48ec91d01d6 0x8cc111493b8ae2 0x1fbc42e8014927b)) (q (w 0x1b8c38086ac90bb 0x25062788421127f 0x108a4a1c52f0ef1 0x1b4c3574945921a) (w 0x6dc0dc820a928f 0x252e38a87129293 0x1ba24a6c9090e21 0x1744300494f8e62))) (q (q (w 0x19be337821092a3 0x240c492c9250e5d 0x17fa4a9c5710c06 0x18dc38b4955924a) (w 0x255e4a685c68c6f 0x256613c81c9041d 0x10da499c4b71265 0x1acc397895b9186)) (q (w 0x1ebc00a472f8c7a 0x48c08e87a78f4e 0x239c3d947af8242 0x1ebe3d787d91096) (w 0x1c9a473c2fd0671 0x6a426a495d8e2a 0x2586090819692bf 0x258e12f8259065d)))) (q (q (q (w 0xf64263c465098d 0x1ada1ecc197031e 0x259639a86b78e2a 0x1c543484967886a) (w 0xe3c4b4c6cd0d23 0x182a4b6c4d712d7 0x1c34313496f8baa 0x25ce000866d12e3)) (q (w 0x18f44bac6c9099d 0x13ec11f856c92ef 0x8fc107497989ee 0x88a4bdc56d0472) (w 0x1a72177c2ef0602 0x25c61c9800112e2 0x25f631987230bcd 0x13644bfc8d50bcd))) (q (q (w 0x192e32582a69303 0x13ba4c1c70d0d39 0x125c21a49858b3e 0x1aa4392868e930f) (w 0x52423884689313 0x263614682229317 0xbc617883050445 0x18b2182c8ff0c01)) (q (w 0xa3c05e462d8c5e 0x10742d284ec8c5f 0x1b7e31986a90dbe 0x1ce44c7c6d1099d) (w 0x1aea468c8d1093e 0x172c2f146bb8da6 0x264e06a841e9323 0x13624cac5cb0bcd)))))) (q (q (q (q (q (w 0x154441c499791aa 0x266e20284349333 0x134a4cec3f309b1 0x1774111499f92fe) (w 0x1a5636986949343 0x23aa329c63b0ca5 0x268e19c833705f2 0x108a4d2c3f909ad)) (q (w 0xd4c20e49a786a6 0x26ae35587269353 0x153c1a685e30846 0x107a4d6c4f909f6) (w 0x1abc4d7c5e70b42 0x19e431a86390e4e 0x189c00046358cee 0x51c0c946278c52))) (q (q (w 0x18e616a85e68c53 0x20e233bc3531041 0xeb42f1467986a6 0x26ce06788149363) (w 0x88a33ec63b0cf9 0xc242ff49b583d6 0x18ec33d49b7865e 0x19ee4b982108c77)) (q (w 0xe2a4b4c96909b1 0x19b4108497387e6 0x26e64d5841e8cdb 0x1a741c949bb8bc6) (w 0x26f617382228d3b 0xbb617f82ed0445 0x15342db82c90c95 0x7c60dc81f08593)))) (q (q (q (w 0xbfe20e85a10bcd 0x18ce31986a90e46 0x1b3c325c7010dfd 0x26fe26c859d0e47) (w 0x27061a985310715 0x176c25e814908d1 0x2716462868e9387 0x1a4a11dc23b0549)) (q (w 0x271e32886938e02 0x13e24e4c07702f1 0x242432749cb8ac6 0x188c3108000939b) (w 0x188e0a281928c43 0x26824e7c2d5065d 0x273420f49a18a9a 0x176c25e8614939b))) (q (q (w 0x274e0fa832e93a3 0x1a9c31e86b30871 0x1754306463d883e 0x261e202898693ab) (w 0x1ec24ebc10b0f59 0xd8427d49d9893e 0x27762e4898093b7 0x135a4efc14502e9)) (q (w 0x204a47ec43b11fa 0x2f24f0c803092e 0xc8430a49e3828a 0x2ac03d83fc93cb) (w 0x25dc359407b814a 0x279e1f988fc92ef 0x27a636986e509e5 0x2ac05283b107f9))))) (q (q (q (q (w 0x27b602a838e93d7 0x178a4f7c0bf083d 0xfcc26749f18aa2 0xb4416785be93e7) (w 0x156416f85e4859f 0xb7e02a813885a3 0x23d61c988f50d89 0x2724f2c5dd13c9)) (q (w 0xbcc4de49f584c2 0x13ec1da84f8937b 0x17ac4d5841c93ef 0x1cc436e49f986a6) (w 0x237c4d585e68dbb 0x27a4fdc2e101aa 0x25542cc49fd84c2 0xdbc255843a92ab))) (q (q (w 0x28062d2850493ff 0x9dc4de4a038872 0x1e3a502c3370666 0x32c46f4a078196) (w 0xce413e88c09413 0x8cc1514a0b8666 0x283611c85f10b6e 0x652507c3f7071d)) (q (w 0x24c0554a118136 0x28562b885fc9427 0x88a50bc7150e69 0x26241c84a198b06) (w 0x28764ae86e09437 0x287e1a989070841 0x288619c82330555 0x186c2f385cb1159)))) (q (q (q (w 0x289625588ac9447 0x23ce45d88f3083d 0x289e17b88a51379 0x28a617482f90445) (w 0x13f2515c4b70c1d 0x27340984a2d869a 0x179448d86e8939b 0x1ba627085510a0e)) (q (w 0x172c48dc9b90bcd 0x142c35c84389373 0xe3c4e38130945f 0x28c60df82aa938f) (w 0x24a2519c3db0b19 0x142251ac57b0afa 0x1c5437e4a378b4a 0x172c2b886e88dfb))) (q (q (w 0x10141b7863c8dd3 0x28e625588b88c7b 0x17a251dc8c70b31 0x1c543704a3d9356) (w 0x24fe49f84ec8dc3 0x1bb250bca170dd5 0x15442f246ed8e02 0x15444f486ae947f)) (q (w 0x1b8e38086e28d5f 0xcda380c04f0a3d 0x26f447589e984b2 0x9f44754a4185e6) (w 0x9aa521c3330672 0x23ac522c2770126 0x290c17989bd1482 0x26f413e83389483))))))) (q (q (q (q (q (q (w 0x291e502831d1182 0x1c9439386a905fd 0x171c38987110e2a 0x179c4ae871285ff) (w 0x25762e586a98b8e 0x1c3a51bca370871 0x171c21d8a49919a 0x23bc2e34a4b86de)) (q (w 0x171c5248436949b 0x3f2528c405149f 0x18742f9847308f2 0xb4a239c0030016) (w 0x259445d4a53828e 0x295652688b692cb 0x8601080230555 0x25362e3894d083d))) (q (q (w 0x1aca52bc57110d1 0xd4c21c84f10dba 0x24f2359c4e106de 0x259451c46dd84b6) (w 0x146a49ec1150956 0xbcc5104965808a 0xaac14686dc9443 0x284a52cc339054a)) (q (w 0x16ec1514a13865a 0x29761a6839094b7 0xa9a52fc3f70721 0x9743064a618b76) (w 0x239618988e494c7 0x142a316c62d0001 0x24c0cb4a6586de 0x29a60eb82a694cf)))) (q (q (q (w 0x2532535c4e10a0d 0x18dc2e34a6d880a 0x8ec15346378dfe 0x1bf637e87128477) (w 0x4aa37fc7110b8d 0x1662389c0050006 0xb545184a6f8ae2 0x29c62b786149463)) (q (w 0xdbc539c4e10a11 0x29de16a895c94eb 0x28be2b8836f145d 0x29e602180490149) (w 0x3f253dc8eb066d 0x108253ec00b0006 0x1c5437546af8d5e 0x29fe1fb873c8dd7))) (q (q (w 0x88a540c25d1341 0xc1a541c2fb05d6 0x23ca542c213043a 0x139444948f3880a) (w 0x196e341865a950f 0x260e1c989830d0d 0x2a263de81151085 0x183a545c5b309f9)) (q (w 0x2a364d082230642 0x29642db85470be1 0x296617b8333054a 0x184630885ab0c25) (w 0x184e50689390be5 0x22da547c3531129 0xf8c46b4a918956 0x232601488c891af))))) (q (q (q (q (w 0x27d24fec04913f9 0x15242c549f58092 0x16262a485888b17 0x139a1c2c3470709) (w 0xd1c1c144e78696 0x10661a484188707 0xd921b1c34506c5 0xd141b34365868a)) (q (w 0x7ce0dc81f286cf 0x15aa2c6c5490b19 0x151c2b6456b8a8e 0x15a62a385688adb) (w 0x76a0ecc1b703b1 0x6dc36e41db836e 0x28ce2a48a328dbb 0x157a465c0eb1195))) (q (q (w 0x6cc0f2455f8a7e 0x79e0d981e683cb 0xde21acc33d06b1 0x6c40e24379867e) (w 0x15fe2a0857e838b 0x71a271c54309c5 0x149c53a41c78362 0x27fe08589fe94eb)) (q (w 0x25ea180c3011419 0x186c523497b8a8e 0x1ba629186e8941b 0x28ba1e5c4a70795) (w 0x150451a4a2f8a56 0x24de0db8936946b 0x2315c62b0001 0x18c400f40018c4a)))) (q (q (q (w 0x189632180b4803f 0x84205ac6450169 0x19ac10846318cd2 0x190e34c83928423) (w 0xe4a322c69b0725 0x1a841c946698d3e 0xebe35183ae8727 0x117a1e8c6a507a1)) (q (w 0x1afc22f466b8d7a 0x1a6e361845e8d33 0x138a22fc6c108bd 0x1b6c271469f8dae) (w 0x138e36c84e28d43 0x16a2351c7070b51 0x1c2c2d446a58e12 0x189639886248b53))) (q (q (w 0x19aa1e8c73107a1 0x1c9400f466b8e62 0xebe39283ae803f 0x1a8a34cc7250d31) (w 0x1c5435246a38e4a 0x1a6e369869a8d4b 0x2d232cc6830cb1 0x1c7434440b58d06)) (q (w 0x18c638e86308d07 0x2321c71d0c85 0x1c7c10840018e3e 0x191638f86448423) (w 0x1982324c70d0c91 0x1c3433346618e1a 0x1a1e38686868ccf 0x1a7a344c70d0d15)))))) (q (q (q (q (q (w 0x1b1c32a468b8e1a 0x18ae363862a8cab 0x198a334c6c70cd1 0x1a0432e46638d02) (w 0x19d634086748cbb 0x52340c8590029 0xd2400a439d873a 0xd161a280148693)) (q (w 0x5234fc7cd0029 0xcec00a46bd90ae 0xd1e1a380148677 0x521a5c34b0029) (w 0xe8c00a4397872e 0x1afe3ff80148747 0x52360c8510029 0x217c00a46c39092))) (q (q (w 0x1b4e43080148d8f 0x5236bc84b0029 0x214c00a46d99062 0x1c1e3b880148db7) (w 0x52384c84f0029 0x1d3400a470b9032 0x563c880148e1b 0xe9a009c013074d)) (q (w 0x241d347158fa2 0x3e00783a68013 0x1a021d3c7eb0e29 0x6f427346818fd6) (w 0x1a7e0d7869e89cf 0xcea35ec7e90d79 0x6f41a5433b8f9e 0x1a860da86a08697)))) (q (q (q (w 0x1a2a271c1b509c5 0x1f0c35f468b836a 0x1b063f086c08d7f 0x1b1a361c7d50d85) (w 0x1fdc36946c78fe6 0x1b5e3ec86d68da7 0x1b6a36cc7cb0db1 0x1d9c38346db8fca)) (q (w 0x1c263ee87088e0f 0x1c32385c7c70e15 0x1e2400a470d8e8a 0x1c562968a4a802b) (w 0x13f2359c5270d65 0x76238ec5eb0a9e 0x8ee153823b0046 0x24007801310b9))) (q (q (w 0x234c2f1471f9142 0x15442e58a390e66 0x82c11981da8e4b 0x73c14782a68e63) (w 0x1d361b788228e8b 0x10ec20683710c4d 0xfbc1d74771886e 0x1d62ad835100ea)) (q (w 0x225a1d7c5711045 0x73415343ef86a6 0x1f3629788388f23 0x18923e7c53310cd) (w 0x1bf42ce4625827a 0x14d41fb86fd8b8e 0x8d611a8a808fa3 0xccc30787e58c22))))) (q (q (q (q (w 0x170c261831f066e 0x206618e83368fff 0x292418c34d0859 0xa8a424c25b04ca) (w 0x167c2f1402b8056 0x231446984ef1097 0x10242038970909f 0x214e065842290a3)) (q (w 0x251242bc3f30721 0x25a41c848598196 0x21860df84f090bf 0x107405f85a50556) (w 0x8fc2b549698846 0x2424462896892e3 0x25c61dc8970948f 0x16c42f885f30546))) (q (q (w 0x8e449c4a4b8b56 0x183a2fbc5f70be6 0x9dc11149398baa 0x40c3134a8184fa) (w 0x2a4e184832e8207 0xe4a4a8c49112a1 0x17d254ac3ed07e2 0x154c2cb4a978b6e)) (q (w 0x3f601680fc9533 0x166254dc28d14a5 0x262a54ec53f0a82 0x10562eb84bb082a) (w 0x1d6a2ebc6530e05 0x262e3f788a11502 0x1bc633486f10abd 0x134a54fc8ff09a5)))) (q (q (q (w 0x170c49c4aa18922 0x211418f87ac9547 0x2a9e1dc856a954b 0x242447088c3083d) (w 0x2aa626986cb0d92 0x88a555c4b90e3d 0xc7c5514aad84ba 0x180a551c6190986)) (q (w 0x17ca557c313093e 0x11b438f4ab18772 0x175448b85f30772 0x130425d871e9567) (w 0x13842b88504956b 0x2ae61a98390956f 0x22a4004800f0da5 0x2af630c89389577))) (q (q (w 0x23403cc0790149 0x2b061f884d8957f 0x1f7a561c30d0c01 0x2b160d881b509de) (w 0x612081c10d0205 0x228a086c73b0cb6 0x2b1e29f85450bca 0xb92564c5cb147d)) (q (w 0x154442742e58cfe 0xedc01483648cff 0x2b2e07c8179085a 0x179a566c5450bc5) (w 0x2b4616d8acf8b9e 0x17fa569c5c30c29 0x107256ac24d049e 0x180a56bc341067a)))))))) (q (q (q (q (q (q (q (w 0x245a56cc24d049e 0x150c2774adb8c32 0x2b3629f8acc95bb 0x142256fc2290bd5) (w 0x92c5354ae1807a 0xbd43d04ae3849e 0xec5704ae585ee 0x2b9e27084ec95c3)) (q (w 0x2ba62a285410bf9 0x1eb2575c40f0859 0x14fc56e4aed8986 0x157411485e495bb) (w 0x2bb657688448abb 0x1572577c02f0689 0x3c360455d930a 0x2b7a4c2c0090026))) (q (q (w 0xd345754adf8456 0x2bce24f8a5495e3 0x289e17b87f3144d 0x17fa577c1b715dd) (w 0x1bb438b4af58ba6 0x2400786d68ddb 0x185257bc87b0026 0x103c2234af98b66)) (q (w 0x25ae4b584d895f7 0x1c7a57ec4070839 0x17d257fc48108e2 0x167c2f44b018bb2) (w 0x89c2ae4b0389de 0x234c462855d8456 0x287650e84ec960b 0x22da583c3110cdd)))) (q (q (q (w 0x105c2234a9f953e 0x126c24886689613 0x126c248869c9617 0x2aa60658aa8961b) (w 0x2aee45480131575 0x26f2587c5510b39 0x290c5208a0504ce 0x153430588a89483)) (q (w 0x6ec0db82a29487 0x290e2a48a429623 0x1842589c5b7054d 0xbcc4de88c10b06) (w 0x111c2dc851a962b 0x291c16a8632962f 0x1b7e2a886de9633 0x2c4258dc2f50555))) (q (q (w 0x13623c4c78905ea 0x39c1a34b1d952a 0x2c862e685e2963f 0x139a591c90b0845) (w 0xac15244e78a96 0x2c96133858a8057 0x2c32593c08d0149 0x4243d94b298c4e)) (q (w 0xd442ad84ec9657 0x211e56b8846965b 0xe2a597c3b506c9 0x127426b4b3186d2) (w 0x2cd62a785ea9667 0x167c30a856f0a0d 0x234c4a785e70b92 0x2cde2e387110e1e))))) (q (q (q (q (w 0x171a354c5a10d51 0x2cee3668b399296 0xf6c1c24b3d89a6 0x2ec0ac450f8a1e) (w 0x2cfe12e833482b3 0x121e2458399090d 0x404245c36f0871 0x8ec29d84f69683)) (q (w 0x3cc2808139084e 0x17ac2d0854f1682 0x3cc15282d50bce 0x204426588cb090e) (w 0x2d0607582a4884f 0x2d0e39988d3147d 0x9c1dd816d010d 0x5b605380ab046e))) (q (q (w 0x8de2a885cb12a9 0x25563fc82bb0ff5 0xce412d83010501 0x28844604b4585ee) (w 0x187452c4a218c36 0x2d1e29685c694b3 0x5b220cc4190b7d 0x3c031809107f6)) (q (w 0x3bc19986bf168a 0x203452c82f701be 0x11dc235861d0f86 0x1fe415d880e82db) (w 0x184a0b6c7fb02da 0xbdc199833904b6 0x5b440782bb0ff2 0x18743fd87c3101a)))) (q (q (q (w 0xd4c58c86fe82db 0x154427e8806968b 0x212c2764b498a9e 0x2d2e46286fe9097) (w 0x203c59c87271096 0x2044403855106a6 0x2ce626588f902da 0x200a5a6c4cb11f1)) (q (w 0x2d3e05f844d14da 0x186c5108b150665 0x75c53b82aa962b 0x1ea408d811f0d7e) (w 0x1fe458a8813127a 0xdbc40487fb0576 0x171c38788cd0872 0x200c5288405091a))) (q (q (w 0x2d3c09c844d0202 0x203459c8b4d101e 0x2c560b688110f86 0x2c5459cc535101d) (w 0x1ea449e87fa962b 0xaac15d87f8969b 0xce418b86dd0ff6 0x2d3e4068a770666)) (q (w 0x65c01f80a300e1 0xd4c279403f8656 0x75440380718aa2 0x6fc01f832f11d6) (w 0x1f0c40680210556 0x2d3c26d8a7712aa 0x203c2e38711118a 0x204458a8137026a)))))) (q (q (q (q (q (w 0x5b44088b4d02da 0x2d3e2268802969b 0x10c4b24b4d969a 0x2d3659c8b4c92cb) (w 0xce418e89bd12a9 0x2d463e1880d066e 0x31406983710cf5 0x29b4568838f0ab2)) (q (w 0x9243c583f70fa2 0x28344de82f50e8e 0x202c3fe87c1101a 0x1a5438888d30f86) (w 0x9b44aa85c70e32 0x13fa33dc61b16a2 0x8cc11c83f714ba 0xccc50588c10e8e))) (q (q (w 0x171c38c86950cf6 0x1f0c406880f16a2 0x5b44088b1500aa 0x2d344098b390c36) (w 0xe441a68b4892ab 0x1a5411983f70fa2 0x139438c88c10e8e 0x9b42e383331416)) (q (w 0x20345a8867b0a76 0x2554407861b0f86 0x2c5402a816d1022 0x25565a688131672) (w 0x154450587d10e8d 0x20345a8826d0cf6 0x204458a80550f86 0x204c59c861b02da)))) (q (q (q (w 0x203c4aa8807169a 0x10c28f416d969e 0x132c0b688f88087 0x1b24466843682db) (w 0x23e62d084368cf7 0x15aa33dc67b09a5 0x153c2764955876a 0x297630c89d4941b)) (q (w 0x2cf258ac5350b8d 0xdbc47e4b498a6a 0x14125a6c3f30932 0x13625a7c57306da) (w 0x13625a8c59b0e46 0x45445d4b5387f2 0x13e416a8b3496ab 0x29a40eb85bb0556))) (q (q (w 0x37c4954b3581de 0x2d5e59d84d89257 0x1c425acc3f30a6a 0x17aa33fc5c70cfe) (w 0x6a45a94997932e 0x2d762b185f496b7 0xe2a5afc1a91691 0x233434a84271062)) (q (w 0x1c44387871911a6 0x248c15282f70b8e 0xdbc15d841b0ff2 0x202440784510a5a) (w 0x16b42d785b10b82 0x200c0b6880507e6 0x155c49444278ff6 0x234c56885eb0ab2))))) (q (q (q (q (w 0x1e2c12485c70e22 0xbdc17a89bd1022 0x1ff43e0880d05aa 0x1852404c7c31016) (w 0x8cc2db828d155a 0x202419782a50556 0xaec22887f901e6 0x5b43e1880d0a6a)) (q (w 0xc7c40784270ff6 0x126424a848f0f52 0x12340b688051006 0x1ea41348960884f) (w 0x13642e4819d0c2a 0x2044460878b0bce 0xbdc17982f5137a 0x170c3e1880d05aa))) (q (q (w 0x232c0d4878a9063 0x18543a385b709b2 0xc74197825d04ee 0x166c2b789e49247) (w 0xc7c197826d1502 0x6a40ce87470f52 0x1d1e3e1880d09b2 0x8cc2cd89a114e1)) (q (w 0x25a2119c32f04da 0x23040ea880706a6 0x1e2c07582ab0466 0x192c41889230e8e) (w 0x242446288d30da2 0x1fe438887190e2e 0x203c29a82bb0b8e 0x109c22585c31002)))) (q (q (q (w 0x20143e1880d07e6 0x8ce24687fb02da 0x75402a8ab9100d 0x2ca2213c2ab0272) (w 0x108c204834f06aa 0x3bc35f8033083e 0x1ff43e080bf01be 0xfc19747479016)) (q (w 0x109c01188eb0666 0x1a543a382ab0272 0x202438887191212 0x20341f985350b8e) (w 0x126c248848d0f86 0x1ea4090849f0f52 0x112c400880f093e 0x278440782bb0ff2))) (q (q (w 0x5b440282331026 0x1b444f9403f8ff6 0x109e2e382338e32 0x5b44028b39101e) (w 0x454479403f807e 0x1d1e1fa895e82db 0x2c523c5c0d511e5 0x1ea626786cd1296)) (q (w 0x2fc16f47c387e6 0x261a3fec39105bf 0x1c3c2e3480586d2 0x20262998b44900f) (w 0x10ea418c35310a5 0x14bc59d485386de 0xbf423f88f09247 0xc1618284d292bf))))))) (q (q (q (q (q (q (w 0xf424b0c5770bf9 0x23342bb836b0796 0x1ae428243cb91c2 0x2496492859693c3) (w 0xccc308825d1451 0x2502556c9a3063e 0x2dc0c9494186a6 0x2ca602f8a5e9573)) (q (w 0x280e466894f1405 0x1da43fd82bd101d 0x285c2ff403f807e 0x2d8602f8a0e968b) (w 0x13ba5b1c405145d 0x19ea5b2c4e10a46 0x107a5b3c48f0816 0xaf4417445b88b6))) (q (q (w 0x2da60d384d8905f 0xaac152828f15dd 0x3e417a8aef885a 0x2db60d189a496d7) (w 0x45424c819d0cf5 0xcfc29a897296df 0x73c1554b71867a 0x2dd60fa851696e7)) (q (w 0x211e3888909108d 0x211c2278b711099 0x1842423c7190d2a 0x11fc2fa484d896e) (w 0x175417d85f096e3 0x18ec3734b778ac6 0x2dee037813896f3 0x111a5bec56f0a09)))) (q (q (q (w 0x231c2cb4b7f824e 0x2c9430748c789da 0x1c642e34b258c16 0x19c1064b818d2a) (w 0x2e161be84469707 0x11425c3c8eb065d 0x3cc09c4b898996 0x2e3617a8b729717)) (q (w 0x20bc3b788471629 0xa3c20b80bc8edf 0x171a417c11d01be 0x14844ae48478a4a) (w 0x2e46122856c971f 0x244a5c9c4e509f5 0x90c2b649138c3a 0x1dbe3b7885a972b))) (q (q (w 0x134a5cbc9010c05 0x1c4458a4b998932 0x255c20e4b9b9212 0x2e7e29785c6973b) (w 0x171a5d0c0df0e89 0xa9a539ca730dda 0x12cc3054ba381e6 0x5360a682d2974b)) (q (w 0x1b0a54dc3211535 0x16325d3c0df01de 0xa341514ba984ba 0x9d44904bab839e) (w 0x2eb62e085149243 0x2ebe18583111251 0x1414284825503c9 0x15445a584ec9763))))) (q (q (q (q (w 0x2ed62ab85e29767 0x1ffa5a7c52b169d 0xbc458047ff8c36 0x35c31642f18446) (w 0x4c3834b01818e 0x2ede3bf8009001e 0x18be20980e70c5d 0x88a5dcc2cb02ad)) (q (w 0x17bc12182c5858a 0x2ee40c845ef8be6 0x172c17085e69773 0x15962b284fc9777) (w 0x2ef613483e30b15 0x19c03687450d3d 0x1ace20286b2977f 0xdbc53a86b90875))) (q (q (w 0x29d60e787c08d73 0x6d40d9836f0a11 0x2f0e2b885069783 0x13c23c8c0fb0f21) (w 0x6d40d88bc586a6 0x1bb637685068363 0x2f1e06f80ef0d3d 0x1bb62b886ed0b8d)) (q (w 0x2f2630a848d149d 0x2f0a488c911086d 0x17c25e1c1b50366 0x2eac5e5c4770ad6) (w 0x9d44908613059a 0xbdc19c83330602 0x18743f381af0f82 0xccc18088ea8c27)))) (q (q (q (w 0xbdc3f381af0672 0x2f3e15e8764979b 0x27ca5e8c5350fd9 0x1b445e687a5093e) (w 0x184c3ed85c70e32 0x24d25e6c7ed17a2 0x2b145d58b771242 0x2f343fa89170a9e)) (q (w 0x2f442e38711118a 0x6bc3f687c105ee 0x7244c649358fce 0x1f9c0d782ab054a) (w 0x16fc2898446931b 0x24d630c89348a27 0x6d40d986ed0fd9 0x7b45e3898c8ddb))) (q (q (w 0x261c3eb498d83d6 0x3cc5e387d30702 0x236428e82a506d2 0x133a4c3c6130fb6) (w 0x112c3eb8bcd892e 0x1f7c1f981b10fa6 0x2f4e30987db0a6e 0x14643eb88050fa5)) (q (w 0xa942d685c501e6 0x26345e988d9130e 0x1f2415e87650f82 0x23142b786130fb6) (w 0x1b4438788cd0e22 0x1fb42e382f70e32 0x24d43fa86ed0fc6 0x166c1fc8742900b)))))) (q (q (q (q (q (w 0x1d0e3e0826d04fe 0x26345e981c90411 0x23ac15e87650f82 0x1c4446287e7035e) (w 0x1e9417b87190da2 0x1d0c38788e1155e 0x171c38b864b100a 0x1fd437687e30fda)) (q (w 0x1f2430987db126a 0xbdc4028743065e 0x1fb42e387170c96 0xaaa309c6130fb6) (w 0x2f4430946ed81de 0x1d0e1da83628c27 0x1e9630a85b5088d 0x20162e584970bf9))) (q (q (w 0x2efc10581eb1379 0x1f7c29b8b73039e 0x6bc22587d31012 0x1fb430987f10fce) (w 0x23663e08381178e 0x2cd2119c48d0465 0x1f4c0d887df0a6e 0x48c08e844b0d3e)) (q (w 0x184c3f88233088e 0x23142e288d90f82 0x11343ed871111a6 0x2efa0d8c7ed0b8e) (w 0x14d40d84233978e 0x29d415341b18fda 0x1c44484841f017e 0x1fb440487df0b8e)))) (q (q (q (w 0x1f4c29a86130fe2 0x6c42de8403081e 0x1f243f68bcf0fda 0x3cc46f87d28363) (w 0xed44bd469f817e 0x73c27c84fb177e 0x1d9430984e50a6e 0x1fb43e487c1057a)) (q (w 0x24d62a88ac491b3 0x231434f88d90fbe 0x1fc42e387111212 0x1f2415e87650c26) (w 0x2f443f681b10fae 0x1a7e1738baa8363 0x18543ed848d13e5 0x2f0c3eb87f5089a))) (q (q (w 0x1c644a786d11782 0x1f8c3f685290e1e 0x16c42db85c70362 0x7a41318bc7054e) (w 0x1f8c3f68529039e 0x19c11947658362 0x81c12f87648467 0x1a7c49081cf0466)) (q (w 0x133a3b2c7e7035e 0x14243ed848d070e 0x1b4422684470846 0x1c643eb8909129e) (w 0x171c53687110e1e 0x3cc2d885bd0fa6 0xa8c0268051017e 0x1d944de81f316e6))))) (q (q (q (q (w 0x6d40d98233040e 0x6bc34f8921039e 0x1f8c3f685290fce 0x1fb43e48bcf0362) (w 0x211c3ef41af8f82 0x1fb40d887e3035e 0x1c4446289348367 0x14940d986130fe2)) (q (w 0x6c43f181af0fbe 0xaec3e441af8fda 0x6ce03381388363 0x6be0d781b10f89) (w 0x1fb20d8c1a11731 0x9142b541af835e 0x16d421641b5877a 0xe1e11c856a8467))) (q (q (w 0x183a017c02f06c5 0xd0c27146138b92 0x1a2e1a1868a89c7 0x2e421a1c3430d41) (w 0x18645bb43bd877a 0x1d960798ba68d43 0x24da3e0c523156d 0x14fc37847c58c32)) (q (w 0x1f262978bb28de3 0xf2a3e9c1a710b1 0x171428943cb894e 0x1f5e0d38aa88a27) (w 0xffe200839507fd 0x100628c85ad0a39 0x1d5a1e5c3eb0795 0x5e228cc7550a4a)))) (q (q (q (w 0x28d434541b5836a 0x8c412b82c30cda 0x2b342f188b70bfa 0x234c35186990e72) (w 0x2cc45d86b50d76 0x10143b7828b0222 0xb0c33640b3835e 0x22dc2fe823104ae)) (q (w 0x234c39c8acd0bc6 0x45c21c86b50d76 0x191c324862106e2 0x2c1a28ec1af0ede) (w 0x178c45b82310586 0x1aec4698739159a 0x19b2310c1af0d6a 0x1c8457485e30462))) (q (q (w 0xc4435187050e66 0x191e0d782b30586 0xe4c06c815f0d35 0x234c3518acd052a) (w 0x191c30087330e72 0x10d41b5836f0686 0x189c315862d0c42 0x14743b78117021e)) (q (w 0x57c0a140d9835e 0xb0c2bb866908be 0x195456688b70bfa 0x1adc31088d30e72) (w 0x36445d86b50d76 0x24f4202876f0166 0x2ce1a7835506a6 0xacc31683430e09))))))))) (q (q (q (q (q (q (q (q (w 0x22dc1b8836f0222 0x23344708435086e 0x107a06cc1af0ede 0x1c8435385e70166) (w 0x10141a9835501b2 0x19c42a883428167 0xb0c18882310b52 0x178c2f3836f0566)) (q (w 0x10d421b88b715d2 0x251c46688e10e56 0x1014059841d0d4e 0x185c4b740b3835e) (w 0x1034082843881b3 0x43c31e410586de 0xfcc2a889968287 0x8ec033834882bf))) (q (q (w 0x8e0db85bd0046 0x261211dc36f0a09 0x16944a642b39122 0x267442786ca8a3b) (w 0x1b1425845a98aa2 0x154c27644b18c8a 0x2c7a310c5a506a2 0x26c420e464581f6)) (q (w 0x1ae2323c8d31212 0x123443981390202 0x1854374888e8cab 0x97c442844b0caa) (w 0x81c0ee81eb04c6 0x220c44689bd1242 0x16c403680071112 0xbdc16a828d0b6e)))) (q (q (q (w 0x1e4407981cd0556 0x6a449189a48cab 0x228443d8759092e 0x248445488910f3a) (w 0xbd419b860d04fe 0x1ae60d48b568d37 0x2d7c3ac46c587ea 0x2438f80a90f3a)) (q (w 0x131425e818d07fa 0xcb430f8615091a 0xbd417b80070d36 0x2e3c45440a98e26) (w 0x23ac10788a51142 0x1d5e16a831f064e 0x24843edc263040d 0x2a23efc549137a))) (q (q (w 0x16dc2d8803106ba 0x1c4c3ab828d0fbe 0xaac17982f70f22 0x652054c007039a) (w 0x118423189bd04c2 0x10b41dd8489074a 0xcb410380a90052 0x16f42db85b10d36)) (q (w 0x1c4c3ab828d0fbe 0xbcc17b82f50f22 0x2a600381cd0556 0x13f41aec3bd0061) (w 0x2a409c469b86c2 0xbdc225869b0caa 0x1b40e682ab14c2 0x122421640a981e6))))) (q (q (q (q (w 0xe5c1d183450cab 0x147c29c820a8d37 0x1f7c34d804d009e 0x16c40dd85bd051e) (w 0xb9c17b82a714c2 0xd94216475785ea 0x1f8e0ce8b488f23 0x1f9e52a87a30f7e)) (q (w 0x1fb624f84991101 0x1fb43d984970f7d 0x1e843f187bc8f67 0x1c9443e47e78fce) (w 0x22ac44988ad1082 0xc243d987e70f76 0x1fb62e0861f066e 0x99c2c1861f066d))) (q (q (w 0x1fb42df851f0592 0xbdc29082010a72 0xa7e14f81b705ea 0x66c164c4991691) (w 0x1e74450887b0f72 0xb9c13f89210eb2 0x21f20cdc1b705ea 0x22ac456884111ca)) (q (w 0x23043d987e70f76 0x26f4286826b0612 0x148414f854b09ce 0x11c027819b1706) (w 0xb54225811f009a 0x6dc17a82f705e6 0x3cc05481350eae 0x15440ce89968337)))) (q (q (q (w 0x22ac3cf889307e6 0x57c43a429f8f76 0x14360ce8b3d0932 0x1f9e27785a5086d) (w 0x1c4438788c5119a 0x1e5424c85510b8e 0x1eda286c50d0f32 0xb22286c50d0cfe)) (q (w 0x1e843de887f033a 0x1fb429a850c8fdb 0x1a6c08d829f853e 0xbdc16a844b0336) (w 0x6fc0db810105ea 0x3cc05481350eae 0xd2408f829e8337 0x6dc0df819b0826))) (q (q (w 0x112c05480f30eae 0x40417a82f705aa 0x1ecc38a419b826a 0x1834450887b1132) (w 0x147c19683271242 0x47c026804f040e 0x6ec2de87df0d36 0xa9c53085b10b6e)) (q (w 0x4d40cd8ba1039e 0x112c05480f30202 0x66e17a82e705ee 0x16f414fc1b30d35) (w 0x2e840e782a70376 0xbd417b80a901e6 0x7b429c450d8336 0x16f4147829e8eaf)))))) (q (q (q (q (q (w 0x2a407982a70376 0x4e214fc2f505ee 0x122421684130046 0x3cc1cd83a506ca) (w 0x1e423efc2f505ee 0x18bc0aa839908c6 0x66c5c547918826 0x3cc011869a8fdb)) (q (w 0xd9432a4023836e 0x19562c1840086cb 0x224a34dc3f316ad 0x57e5ac88ab02be) (w 0x14cc2a88b4b16c9 0xbd43cc8ae50f36 0x146433f875c8f37 0xbdc3cd81a90eaa))) (q (q (w 0x19fe0d4875a8a33 0x19540af85190f3e 0xbd417b82d50c3e 0xcdc1b283950706) (w 0x18bc3c8814f11d6 0x1bc03380230826 0x24843f6820303ee 0x6dc0df87df137a)) (q (w 0xbd40cd850d053e 0x3cc17982f705ce 0x1e9a011c44b0152 0x1c345ac88eb0346) (w 0x83442e806f065e 0xa941478b111706 0x87c07982ab0392 0x160c30a415f84ea)))) (q (q (q (w 0x4ac13387008337 0x14e45c38139065e 0x258c0af82030257 0x112c054821f04ea) (w 0x16ec2d88b1116e6 0xaac0e482a5051e 0x1ee20afc0f30046 0x133c24c8139023e)) (q (w 0xfcc2e387190da2 0x21ec340853300ce 0x57c11189191142 0xa341478b110152) (w 0x8c15581c9054a 0x1f42011c44b01e6 0xc4c4ad415f8aa2 0x2e0a14fc1150956))) (q (q (w 0x88c03381e90256 0xa340e487091242 0xaac2d885bb051e 0x2a40798b73054a) (w 0x8c22587dd1112 0x12ac1898a548257 0x234c2a88b028a1b 0x171c3888519918a)) (q (w 0x6fc0e785211106 0x1e42380c207041a 0x4d403387091742 0x29cc441475581e6) (w 0x22145d0852d06de 0x7740f481eb0e12 0x21cc05487550e02 0x26f417a82d50896))))) (q (q (q (q (w 0x1f7444482e71242 0x222c09582f7111a 0x7dc09c47018046 0x1c24147811b1746) (w 0x283a3aac0f303d2 0x187a3c8c87306de 0x1a543c888850caa 0x171c1ca87190706)) (q (w 0x53c101853306ca 0x2e843178ba31106 0x1d4c384828f0826 0x15409a806f00ce) (w 0xbdc17a844b01e6 0xbcc47583371116 0x1c043aa82e71242 0x22243ee812b137a))) (q (q (w 0x1c22095c0a90046 0x4ac09c811f0236 0x2a407980230e02 0x1d040d487868047) (w 0x6740d1873e8153 0x152450c40a98152 0x1c32095c5c10a3e 0x1d6400780090026)) (q (w 0x170c25984468407 0x92c12a859a86cb 0x9562d089608497 0x1bc2317c31f1455) (w 0x19562cb859b0456 0x2842378c9011429 0x90416247018646 0x6440b9817504ca)))) (q (q (q (w 0x155449442418326 0x6bc27884ef075a 0x42c251843684cb 0x12842538928858b) (w 0x16e4216473f835e 0x1d560d78a348e83 0x2142000c1af0001 0x6bc3164787835e)) (q (w 0x189e0d786268c5b 0x19ba315c1af0c55 0x6bc338466f835e 0x19b60d7866c8ce3) (w 0x842318c1af0c61 0x6bc3b84211835e 0x1e460d789288ee3 0x2eba081c1af0205))) (q (q (w 0x6bc580479b835e 0x1e04225887c835f 0x374074885c8fbb 0x1fb6315866e8fbf) (w 0x7923f8c3f50eb9 0x180a0f2c66d0cce 0xfcc2cd4667894e 0x211e27089408feb)) (q (w 0x4c004800f0e11 0x18b41c948519112 0x84147870690b3 0x28a419c48d98546) (w 0x11841ef8bb691cb 0x16042308bb69203 0x18642e08a5d1272 0xbdc56d88fb0772))))))) (q (q (q (q (q (q (w 0x297448089389247 0x2b6c47d83b90c32 0x2cfc2c5490185ee 0x1a7c3b4492985ee) (w 0x1dfc11c856b0446 0x24a42c383310ece 0xbdc56d83b90c32 0x2cf23b4c92311f6)) (q (w 0x1dcc4af8761033a 0x1ddc3b1811514a2 0x11845db84b5098a 0x14a43b48611091a) (w 0x170c3c0876d0eea 0x186449189010ef6 0xbdc56d88fb0772 0x8e430c83388ed3))) (q (q (w 0x1dfc3b387691182 0x1de23b4c2f715b6 0x16ec2a7855109fa 0x91412181789203) (w 0x6e60dc89b4848b 0xdc40f0857d0a15 0xe4c34e81af0d16 0xdac21a41e18f22)) (q (w 0x6bc1a14923894e 0x4621a1c36f06e2 0xe0428d41198002 0x24d62e281ed1253) (w 0x2d5c20f83e90f0d 0x1a723c3c34f06aa 0x290a49bc495091e 0x25060048abb0b86)))) (q (q (q (w 0x3144b0c34f10b1 0x237c4b1c41d01a6 0x25ee1b8836b080a 0x2616255810b086d) (w 0x22844c3c2bb107d 0x26960f8851e931b 0xe6c27b802f09f1 0x2cc2017c54b0a8e)) (q (w 0xaf45db49b1869a 0xe841cd844f136b 0x14dc27c4a11874a 0x28ae011880c9433) (w 0xaf440680230efd 0x209c450883f1422 0x8045ba4a11931a 0x145251ac54b0a92))) (q (q (w 0x1524539c51700a2 0x7ec4064a758a96 0x147c1c0841883f7 0x15340058a7503f6) (w 0x10662a583a50a92 0xa942df80b90d01 0x10642a5854d0056 0x263441383271422)) (q (w 0x2fc29a8a6c8173 0x2e42e282a510f6 0x263441388a1064e 0x29b205cca1110d6) (w 0x28d40ec4419817e 0x106415541d98432 0x1a7434584e903b2 0x101425086a30c8e))))) (q (q (q (q (w 0xc28088550a7a 0x23842ff83cd0e22 0x29542e585c70e1e 0x2dfa0ecca750a42) (w 0x76457b868b8702 0x17e452a8325091a 0xe841cd8221043e 0x29d42908309074a)) (q (w 0x147c0f6880c83b3 0x2aa62a585490702 0x2aa443d811514a1 0x290c18f848d0f72) (w 0x21ac45081d91152 0x20fc2de82831422 0x17c4452898d104e 0x151c195854d064e))) (q (q (w 0x2e42d88a750a42 0x28d422289a483b3 0x152407782ab0272 0x26d4010854b043e) (w 0x16c41d283a10736 0x7643408327107e 0x263441380b9051e 0xe0c28f40219142)) (q (w 0xaac51a81f1134b 0x8415e877f01de 0xa3c41f81d90d02 0x263441380b90b62) (w 0xe8410f85491142 0xaa010c3270a96 0x734406402b8b62 0x76607780b98556)))) (q (q (q (w 0x224427e81cf1019 0x22842a585471012 0x151c2a685f08eff 0x21ac1b1877e936b) (w 0x22940ec839b0896 0x7661958327136a 0x211c3bfc9191019 0x10140df8221043e)) (q (w 0x2282423c87b10d6 0x14943bf4a1194da 0xaca51ac221043e 0x211c290802f0a4e) (w 0xa9415180bf01e6 0xe941d0839b0b62 0x28d427c8890805f 0x151c29088a10a4a))) (q (q (w 0x29b443545258a96 0x1ee2423c0bf01e6 0x28d618f848d16aa 0x172c38284e10efd) (w 0x290a3bfc221043e 0x23343bf88a9146a 0xaac20285c70e1e 0x211c41f82a50506)) (q (w 0x8444c802f0a4a 0x26d445281d910f6 0x28aa010c3270656 0x2284010886b089e) (w 0x172c24b80b28043 0x7664c38826805f 0x209a141c2bb1141 0x860108525931a)))))) (q (q (q (q (q (w 0x20fa3bfc5cb11b5 0x261e5db88db857a 0xe6c1d083a50042 0x1ae43ce40219142) (w 0xe941cd83a110a2 0x28ae2ac87908d73 0x87c4528a271369 0x21441fc86fc946b)) (q (w 0x9fc101826d0c36 0x14a41cd83a50742 0x1bf640685511142 0xe6c42883f90d71) (w 0x1c5235cc3a50742 0x1ae425b87b9022a 0x1234465887b107e 0x183430885b10b86))) (q (q (w 0xe8413f82030dfa 0x14a4406839b074a 0x15342a480211142 0x26d235cc98d104e) (w 0x87c4528a270c32 0x1bf435c89868dfb 0xe841cd898d104e 0x2eda35cc8a1074a)) (q (w 0xd8c38a80f3021e 0x73c15384fd005a 0x151c1d283a10736 0xaec41346fd8a96) (w 0x21ec41f86fd136b 0x18442d885c3091a 0x152445088910c1a 0x263c38c46fd8a9a)))) (q (q (q (w 0xe6c1d088510b8e 0x2d044da498f874a 0x65c04e800b02ae 0xe84110821f0326) (w 0xac4da4a43874a 0x290c08d811f0d02 0x126430a87b90b62 0x1524450898f091a)) (q (w 0x186c42883f90a9a 0xe941d082030dfa 0x68c5a4402b8736 0x185424684c30f72) (w 0x263e2a4854d0b86 0x20fa4dac0ed0271 0x22844c7887b0056 0x80c37e861b10a2))) (q (q (w 0x261c1cd83a50742 0xe8413f86fd065a 0x14a4406839b074a 0xae35c80211142) (w 0xe2a35cc5cb13e1 0xfdc48146fd86de 0x22842e387170c96 0xe6c1d283a10406)) (q (w 0x9b429588a90ae2 0xae015880d04fe 0xe6c5db88db1141 0x762101c3a50742) (w 0x13e4110821f1232 0x2034448854b0a8e 0x22845cf85c70a42 0x261e074813891b7))))) (q (q (q (q (w 0x29724c7c111086d 0x186c2644a438b82 0x22a42e0860d0c2a 0x15242a6817b053e) (w 0x5ee21783a50742 0x132606f80ef0d01 0x2976027804b032d 0x4e407580df02ad)) (q (w 0x64c0cb809d0146 0xe941d08221043e 0x48421f82030042 0x14941d083830406) (w 0x2334470817a813b 0x21ec46d870f107e 0x1ee401588990042 0x80c226809d813a))) (q (q (w 0x47406f81388147 0x224427e81d7068e 0xe2c02a834d06a6 0x28c44483f3071e) (w 0xda42a585470fd6 0x1a54101898d104e 0x228429a88db0e32 0x112c43540a3813a)) (q (w 0x27410180a302f7 0x123452e87b8813b 0x20fc466899b11d2 0xda401088db0e1e) (w 0x226404e838110f6 0x2e2c41340218056 0x13c0228203131a 0x86010886b013a)))) (q (q (q (w 0x13e28f81fb0a29 0xac44c854b0a92 0x2654513409d8042 0xa9445480a385aa) (w 0x234c04e85b10b82 0x236c413871101e6 0x2264101821f131a 0x27bc152409d8056)) (q (w 0x22a443d84050146 0x87c2d885c10b8a 0x1fae1a9889083f7 0x242446981fb009d) (w 0x263446d88270e22 0xac44c854b0a92 0x8604e886b0042 0x87c448891909f1))) (q (q (w 0xae2a585470442 0x2e92027c1210271 0x2762a4854d0b86 0x236e0bb802702e9) (w 0xdde1bb8117146d 0x19b24cac0dd0d01 0xa8a4cdc1c50cc2 0x19c437b4a378b62)) (q (w 0x29d6028838494bb 0x1792554c02b1019 0xb5419c4ab78b96 0x172c5a185fe9577) (w 0xab43bf4ac58ae2 0x2c061f98bcc95d3 0x271627689c50715 0x154e2aa85530f21)))))))) (q (q (q (q (q (q (q (w 0x2c0e2f189ab1351 0x8ea4b3c9671429 0x259c39a85a50dd6 0x8ee1b78571142a) (w 0x17f24b3c04b0709 0x166a2bdc49b0af6 0xb642f24b078aee 0x15e43364b1f8b9e)) (q (w 0x2cd62e58a149663 0x2cfe27083530f91 0x2246448891909f9 0x2d062cd822b0b2d) (w 0x1992448c34d1121 0x234c5da4b438422 0x186c3084b4b8e22 0x79e5a181e696ab))) (q (q (w 0x2296452861d1469 0xcba323c4050c8d 0x172c01083090c72 0x21ac0fd851e8c73) (w 0x15240f8844f0706 0x80c2a583a1043e 0x4e4022804283e3 0x113c435841903f6)) (q (w 0x80c450854b0a92 0x80c42388a08087 0x147c0fe8514908f 0x10c0fd81f10706) (w 0x10bc2a583a10a92 0x211c227886b0272 0xd5431640438406 0x122c1c681170222)))) (q (q (q (w 0xe4c021889906de 0x15443584050c8e 0x215429e8139089e 0x20fc10188d31212) (w 0x15c45324043908e 0x28e05182aa83e3 0x46c08f8681039a 0x17fc1e684a10086)) (q (w 0x28e431c87b9116e 0x23344708695107e 0x1c44387871911a6 0x80c10f88470b8e) (w 0x10e45285cb1142 0x80c021844d10f5 0x222445081d9007e 0x22842468a508087))) (q (q (w 0x7ee101844f10d6 0x22640df86b31231 0x182c2d885c1054e 0xfc50880bf03f6) (w 0x15242a6844f10d6 0x1ee408a8221043e 0x8430d883f125e 0x10c45488890406)) (q (w 0x2720fdc8a103b2 0x22a40fd887b0c36 0x2aa2021c8890086 0x10c29088a10a5e) (w 0x167c28340438a4a 0x7ee2b88a15013b 0x209c406802308a1 0x10bc2658203131a))))) (q (q (q (q (w 0x1b44c341fd8086 0x18e62e6897a871b 0x189a359c42f08a1 0x78c1bb4847822e) (w 0x94412b850686ef 0x2024448863284a3 0x171c388832f144e 0x87c406802310d6)) (q (w 0x842a585470442 0x80c02184cb1142 0x81c4d389188a8f 0x88410f80bf026e) (w 0xe422a5c2030042 0x1a041fa8ba10fd6 0x1b403780670eb2 0x1fae021820300aa))) (q (q (w 0x134c53c81a90eb1 0x13242a5879d010e 0x1fac09c80ef01d6 0x21ac010839b0432) (w 0x80c02184cb0046 0x1104194860a90d7 0x1a042e181cd0556 0x48c08e83250992)) (q (w 0x1a54368886b0242 0x171c38887191212 0x15242a68547101a 0x80c4508221043e) (w 0x22840ec81fd10f6 0x22260df82068a8f 0x242434a86d110d5 0x171c40687110e32)))) (q (q (q (w 0x2e4340486b9142 0x21ac091811d0992 0xb540fe887b0406 0x8c42ce40b98a8e) (w 0x228405c81d88a8f 0x21ae1a98a468173 0x2652448c353120d 0x111a44cc20301d2)) (q (w 0x153456948a5808a 0x12340fe887b0a92 0x2e043f545498172 0x203445080eb0272) (w 0x76645081d90406 0x12453c81910151 0x215429e854b0f0e 0x203405c848d0042))) (q (q (w 0x1c4448480bf0846 0xcc02188a10b8e 0xe6c07780870992 0x80c06f81570432) (w 0x7660ec83a50442 0x1a540ec87eb0271 0x80c45085c70e32 0xa0c41341d9901a)) (q (w 0x80c0bd883f03b2 0x5d20ecc1fd10f6 0xca411081591132 0x474340848d1282) (w 0xe941cd83a10246 0x1ee424f88a90a92 0x7f443d81d90242 0x86602180b90406)))))) (q (q (q (q (q (w 0xf9c1fc80ab0eb1 0x8643ce819d16ae 0x106c241880d00da 0x87c04f84cb0042) (w 0x1a0424689410c32 0xe6c1d08123023a 0x1ee424f88a9074a 0x76409080430172)) (q (w 0x22840fe887b0406 0x80c0fe887b02f6 0x10e06b86268043 0x1484450852f0055) (w 0x86292880d0042 0xae1e683c30b35 0x146a05cc3c9121d 0x8a42ce417b83ba))) (q (q (w 0x210c47d884483b3 0x80e0a3818e83fb 0x129c2e586470725 0xdac42c42198942) (w 0x187419c421f86aa 0x1da43c2422185ee 0xe4a141c76b0f06 0x174c561439b869e)) (q (w 0xf242e883928743 0x1c121d2c6030c02 0xd3c10f83430ba2 0xd0e063840506a6) (w 0x138a1e4c08d00a5 0xf361b5836f0cd2 0x17a2264c2fd0f1d 0x1072292c5cf05b6)))) (q (q (q (w 0xdc410f439b8736 0xf8c30a421f869e 0x44c0d7453d832e 0xd3c10f83930872) (w 0x128c089c0c7080a 0x2040bc45498952 0xe4c1d6859c8a97 0x1874447454d952a)) (q (w 0x44421c45e98c32 0x7f60fe88148d03 0x1d660108a210665 0x88a3c3c0211181) (w 0x8447542238042 0x1ee601087c48f3b 0xbb23e2c0211345 0x844bc42ed8042))) (q (q (w 0x203601089bc8fd7 0x1b72413c0211451 0x8453d46dd8042 0x21560108a82907f) (w 0x2a32177c02105dd 0x84502487b8042 0x2601080089133 0x17da450c0211415)) (q (w 0x8454045f78042 0x3e010800e9153 0x2882009c0210025 0x8452048c18042) (w 0x241e0108aac91d7 0x24822f7c0210bdd 0x8417849198042 0x906010824085e3))))) (q (q (q (q (w 0x2392490c021170d 0x840dc48e58042 0x6e614487048043 0x462144cacd1145) (w 0x2032058c76f0162 0x186c3ac833704ba 0x6e62e781b88233 0xcba08cc1190c21)) (q (w 0x186c483425d84da 0x25e6004870a9283 0x261e4278a310bd5 0x1b1a172c63105c9) (w 0xb9c48c498d8026 0xc7c30d83370666 0x1d9c3c287630eee 0x2d609e80b4932b))) (q (q (w 0x211209ec8d3130d 0x268e3c28987857a 0x26f63b689b314d9 0x29aa502c2bb0ed9) (w 0x24244d44a0b83ba 0x284620285c70e22 0x466460861b0231 0x15442e3813d0e21)) (q (w 0x230615d8aa4827b 0xce4510c2f30f0d 0x1e1c1994a27866e 0x289c13a8279101a) (w 0x4bc10f838e944f 0x17aa097c33d0186 0x73c16a82a71202 0x4bc480c77916e6)))) (q (q (q (w 0x123c01f869b099a 0x10145ce834d017e 0x1c6434a871111a6 0x32c572412f8b8e) (w 0x28a644a878316e6 0x253401f80bf025e 0x1e5a097ca11080a 0x289a518c883171a)) (q (w 0x32c518861b0f12 0x10e23c4c0bf132a 0x240408580c3043e 0x233420e8ad7069a) (w 0x1c44387890911a6 0x2fc01f84050b8e 0x1e2601f87890946 0x32c5b982f50f45))) (q (q (w 0x240605f8785112e 0x2fc48087891451 0x29b4097803f1422 0x173c1d68a2a825f) (w 0x209c2f385eb0492 0xaec4de478985aa 0x25e2480c12f0ed6 0x1e1a4bcc013001e)) (q (w 0x2656199833904f2 0x4bc48082bd1365 0x15c1c7412f94da 0x6bc10f81ad00af) (w 0x3543b7854d0cba 0x6dc15341ad818e 0x106c228454d8376 0x2406265865d885e))))))) (q (q (q (q (q (q (w 0x1074469834d0e39 0xb542e389570e22 0x22340e78b7314c2 0x46420289011106) (w 0x46624680bf0a9a 0x47c2d888d71791 0x64c0ca82d30202 0x9e448c89a1028e)) (q (w 0xc7c197827504fe 0x2306460832e9367 0x12c4497826d0055 0x207c30d876f0f56) (w 0x1e244bd878c937b 0x20544de84a911d2 0x192c2f3834f08ba 0x24244698633119a))) (q (q (w 0x1c44387871705aa 0x207c30d85c7132a 0x1e263b7882b0f8e 0x186c3da89b30f2d) (w 0x27b409c497b932a 0xf1c1e184390202 0x17ac22e83ad0962 0x233434a841d0bce)) (q (w 0x1c3c38c890911a6 0xb543b785c70e22 0xeb6202848d12f6 0x22343de89410f41) (w 0x10721d6c48d075a 0x1c3c48488cd0226 0x12a420285c70e22 0x3543b783ad0946)))) (q (q (q (w 0x284408c89010f12 0x44e097803f017e 0x341d6c2bb0db1 0x44c4a0c011000e) (w 0x284408c89010f12 0xaec4224113807e 0xcda3c4c82d0233 0x2dcc40689190636)) (q (w 0x9b43e2497b8d3e 0x20b406a81ad0f46 0x187c34d84cd12f6 0x126424a848f0f66) (w 0x2fc096842f0996 0x1c6434a87f7112e 0x242420e87170c96 0x4bc01f85c70e22))) (q (q (w 0x4be20281131422 0x2dcc53082d50e39 0x137419941ad839e 0x24640a381750f3a) (w 0x1efc3fb88c104f2 0x10e401a838e8e3b 0x12c410f86270786 0x11742e785590cda)) (q (w 0x209c2f385eb0492 0x15243d1871d05aa 0x6b441680d5018e 0x6c097888f069e) (w 0x233434a841d069a 0x1c3c38c890911a6 0x225c3fb85c70e22 0x101405f8113115e))))) (q (q (q (q (w 0x6e01f876f1422 0x44003800d0db1 0x6e00d8a6c8227 0x2652097c2bf1409) (w 0xcba22ec2f71622 0x2052258c79d1232 0xa3448c4549857a 0x2c4415582a50f72)) (q (w 0xbac48c471d85ee 0x1f1c3d5892f132a 0x246419b47b38c32 0xbec17587b98f0e) (w 0x1172460c619132a 0x1f1c460445d8c32 0xaec08988c09367 0x6c01f845d1366))) (q (q (w 0x1a7c2ec8bca88bb 0x9d418089190bee 0x1e244dec2f70442 0x1fdc48085e9111e) (w 0x6e00d845d1026 0x65a22ec3230445 0x17a608f80991772 0x20e23fbcae11761)) (q (w 0x1fec09e8843035a 0xd344698a6d017e 0x171c3888909083a 0x14dc5c941ad880a) (w 0x24007898c93db 0x28461b88438931b 0x66a278c4e109e1 0x28420cdc5c10646)))) (q (q (q (w 0xfe439e4a11822e 0xaf43c14a2996ae 0x289a51ac8431463 0x15442794a418c36) (w 0x29ee0e789ec94f3 0x265417482f90f71 0x20da540c61b0f73 0xafc3b64a838576)) (q (w 0x2a560a38222951b 0x1f2c3fd8a810f1d 0x2c606b80b08ff7 0x24009800f0029) (w 0x35e503876c802b 0x2902503c1bf09dd 0x29b405f84510a9a 0x902554c42f0836))) (q (q (w 0x2aa401f4241828a 0x179c31c84349553 0x1c4438788d3119a 0x1dbc20285c712ae) (w 0x20ac3c6899505aa 0x207c4d98a810c36 0x6c01f8aa90f8e 0x173434c46399202)) (q (w 0x227429b84fa8d33 0x2a3c0e7836f14c2 0xa1c05a489d869a 0x18e44808a82816b) (w 0x18e406a87fa850f 0x29b431c82bb050e 0xfba31cc9a3050f 0xfdc1c886d31742)))))) (q (q (q (q (q (w 0x1d7c02a806d00ce 0x1a5420c8b7b0272 0x29440808b150e32 0x204c31c801b105a) (w 0xa1c08c401b850e 0x132c229401b8036 0x20e2143c42f0836 0x35c17a8b7313e2)) (q (w 0xfc2e588d3017e 0x114e00d85c70e22 0x2fc5b989f10ef1 0x1c4446985cb14ee) (w 0x114c01f82bd0b8e 0x11c0c944538036 0x51c2584639832a 0x12c43ce86388963))) (q (q (w 0x1014229841e8c73 0x114e2e387111212 0x1daa3fdc4b102e9 0x114e22985498a92) (w 0x255e19782790ff5 0xcbc1dd827f0109 0x12c43ce87fb02e2 0x1fee30e89bc8963)) (q (w 0x268e3bb87670f06 0xaac0db8a591085 0x26cc17b88429367 0x1fec42149b3906e) (w 0xa1c22988370f96 0x114c4d182bd007e 0xa1e2a4803f050e 0x1c320d6c5df0359)))) (q (q (q (w 0x46c08f86c102be 0x9b413f81ff0272 0x7340e48b731242 0x1c43db415f8556) (w 0xaac5b981bf02be 0x1c62e38711118a 0x1cfc3bf84e30371 0x9242a885590f36)) (q (w 0x1c416a880d0bca 0x1c3c47088d3080a 0x171c38886470cd2 0x1dbc25384a10b96) (w 0x1c600d84ab035a 0x1c40db821b0145 0x6c2e3871111a6 0x171c523871080e3))) (q (q (w 0x11443fd8a8f112a 0x106c1558b73036e 0xe6a051c071085e 0x24244668a110c5a) (w 0x3142e387110e1e 0x26cc0518ae501a6 0x1dbc20280bf00e2 0x6c24b84a70942)) (q (w 0x1c6143803f14da 0x28e033811f0271 0xf320afc11b0481 0x18b414586a31352) (w 0x46c21c870b002e 0x2424051876f0202 0x6b620288151422 0x2bc31383550839))))) (q (q (w 0x6b409c806d0e16 0x1dbc20288151422 0x233434e89090146 0x1c4438782190c8e) (w 0x12843b785cb0b8e 0xfc25587ab094e 0x6b6038801b050e 0xccc19c82790f39)) (w 0x86648c883e8373 0x86e0dc82fb05d6 0x2418c3a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(13,4649124500410815144021),(15,126033025614159698469126149),(16,1040433780048076967),(17,1008923426667438233),(21,1657381843852976176),(23,4686035998007800537143),(31,168),(33,119989023840511190087385094),(39,968361341327933576),(43,12101532530699875262471),(56,448170868138529172266330791988),(58,15385147562957692182545),(60,6494033123002691993736),(61,67707446749697457930748040),(78,13208422760010325221414),(81,761195758468890759),(84,711654512695975969),(88,210466129132569437224426446854),(89,38388007008273741109698615),(90,1072080858955935917306779172883),(92,14093884498192559104071),(107,702645110458204181),(108,9408979023553500029150),(126,7822306782151550607506),(129,14647012062339038109700),(130,1540287703248216083),(134,115758115495227372037423126),(137,1335350),(140,139646433435701),(149,631419243840446821342454792354),(151,10201538613),(158,6678387956155306279013),(161,3800421139084684238868),(166,75564874335441879278280851),(172,981886983952621719),(175,549711874340248885204398276755),(182,3468379745757912358932),(189,9076843046387410583591),(205,9408965504507206557855),(214,3002106142924185789325670819209268),(215,15089819494550180372486),(216,1585320400987086873),(217,761192459732680839),(218,8744783632612264747156),(220,1153024870042583199),(226,1315079681447600132),(227,1315106069726666756),(236,13577290084189959856173),(237,1026919682631049348),(240,17978397957210331316203187693486837562895403865988163585802261),(242,32038674285319895036256262),(243,32040297616812779986280454),(248,13208440771110232580134),(249,126455515504774),(252,855787294636171401),(253,115465624213968196417077286),(254,990861195576000564),(257,7010605008561659625614),(264,1769972931565568044),(268,9445570729839324053663),(269,1153060604170485919),(271,262470492369558261266127536146),(272,139103321890992),(273,102266259734690),(281,1130524467044843668),(282,9408970012502665863330),(283,38388006954236044078727216),(285,4686022491058282938455),(288,1139534412125585567),(290,1067474069576982676),(293,1657381842846081063),(296,13208337187768711503919),(298,1720444882952806479),(302,12752224305),(306,484579704875981214396874133141171615416356),(321,684616420914790424),(323,45943645734860487295410228),(324,25503432811),(335,14094852773211485429791),(345,1026940575633997924),(354,12617982821817683009561),(356,544988887064510495),(359,1108009767241474203),(360,1711436586065240109),(367,84122706026505),(370,32038784983802034472189980),(374,851279847053607069),(375,1139514621721690274),(376,76473265944715673285705885),(383,4612231011162609188924),(384,1153060604975915181),(386,4686022487209387999264),(413,80273342496835),(417,4605276764553005239723485886665544237253304326),(418,887298196832829572),(419,896305396087570564),(420,950348591616016516),(421,124804368744580),(428,11953940565911115702276),(430,76171071275208273185276037),(433,116561924366468),(434,9408852905719624155286),(435,125358554259588),(443,108211478896886720403791879),(444,12027736550504854511622),(449,117661570228358),(450,126457663250566),(451,130307430383793),(454,761194658957279365),(457,15053020595190753755202),(459,923326993851793540),(462,932334193106534532),(464,1720444882952609823),(465,986377388634980484),(466,8276168942867201469388755357417534),(467,119860593524899),(470,657599221734514741),(471,1035926878865449012),(478,16913375373),(484,59847953106111429574983815),(485,227057674674255),(487,846776247359185044),(488,124825649582289029129879566),(492,628941247698974383220349649038),(503,1144039658134085701),(511,15034097808),(512,1071984270166769830),(522,1139531116677685405),(524,671102871911718997),(531,66527433597022),(557,1531276106215890964),(558,9408699767386824523935),(559,15495814512753716641818),(569,76473782476075430529114247),(579,1135030266232471708),(581,1540287703248683030),(600,465517444817275579891757252740),(611,9371954918370892693659),(612,139100904931356),(627,15436906723),(632,13134550211474074664996),(646,38388007003775639040221215),(647,131407277514886),(649,619042261483807790925434208406),(652,15385147564608570490916),(654,544992736160948244),(658,1711436585125765149),(670,631424986976067851716553597078),(675,13577272056596035665965),(676,98966248038452),(677,8117490733721517793428),(678,12148039828),(681,269902968825080357342314709038),(686,114861087508177387602190381),(687,13429788191944442740780),(690,8449626711987856973988),(692,138554371768492),(693,130307430383788),(694,138554371571884),(701,14093884496543895789647),(703,13503584176538181550126),(708,139654017630382),(709,131407076245678),(710,139654017433774),(724,4612154448320481493024),(747,3023129),(756,549711271537546043973914738823),(759,77380587633858430155210914),(763,77380587498732848208527522),(776,1153061708313116862),(777,9445881518899099844731),(784,1603338648727216205),(785,8191210140077953040531),(786,1022563257273840241868556894227),(787,1787965337157812228),(788,8191210155471250104470),(789,1823994134176776196),(790,1842008532686258180),(791,9445881521099733999775),(792,1751958533056086060),(793,1878069769795043388),(794,1391681010038964244),(795,24764162152),(796,549702203302671888390647160967),(797,3547445),(798,463918596079403028),(801,14352044320389790793794),(802,7859209291242790887558),(803,15385147574503235821645),(804,3252501),(805,3481969),(809,3547417),(810,61147003097275227364555517762478899266),(811,2892061),(812,3547421),(813,3547423),(814,15033098325),(816,3252517),(817,3350821),(819,14093884489945752133694),(820,14942340130748496445506),(821,15237560095721782919194),(822,1783483730447679532),(823,1819512527466643500),(824,1842030525603495980),(826,3350833),(827,1026919676791791668),(828,125350030385206),(829,3579091736498884837398),(830,3547447),(831,648584323548848157),(832,12617964804669589348371),(833,3187015),(835,3252549),(836,3252551),(837,74357461301979076927676551),(840,3449161),(841,3481929),(842,3514697),(844,15385147559110341443610),(845,66527433596960),(846,14610298737421724516418),(847,125906632220841),(848,140204712960173),(849,1878068121400131634),(850,1896082519909613618),(852,563016480854794300),(853,3449173),(855,309516445619280203025519771668),(857,15034122327),(859,3449175),(860,208915733127269),(861,3514711),(862,80273342496875),(863,92368775725188),(864,1026900988382969956),(865,954843394345042004),(866,544992736026271761),(867,1134987379439861884),(872,3514721),(873,1143994578694602878),(875,963850593599782998),(876,80273342496822),(877,1035908187637710950),(878,105015844151461),(879,15385147564608570695748),(880,3449189),(881,3481957),(884,4686036001307274739750),(885,3449191),(886,846776246755074181),(888,38387896242242555669512224),(894,12101532543345400348740),(895,27918278760),(896,9408839390520346402970),(898,1860053722890649650),(899,684627416702812184),(900,1008886589873487968),(901,810728206269186100),(905,117658348609669),(906,544992186069606422),(910,1148557005348479124),(911,119860593524856),(913,3023201),(914,4686036000206823546911),(919,15237582613719651172374),(920,574473093641759578005508784260),(928,1022438075987951764),(929,130306356584580),(930,1031423831812767891),(931,1585320401456832529),(934,1035926876180766772),(938,314470321470415540720478142508),(939,1049464068845658247),(940,77380661308227141451923604),(946,815235655193903188),(948,1148557005348339736),(951,67),(952,119998505593084561080893444),(959,1720444885033345086),(963,140200551743650),(964,139650057355385),(965,3468379745757778124822),(968,262470492037476332793191841836),(973,2576128490155799620174094440783916),(974,105014904504479),(978,631423777755100336306609701014),(979,711649014467035166),(980,66526963810384),(983,689133764974657566),(985,9408978987264984383518),(988,1153061703682113693),(992,1612358492500041798),(993,8120967262),(994,1153018272503029917),(996,563016480653590596),(998,125352446599222),(999,1026937271394050132),(1000,66527701630993),(1001,3579051200253008257049),(1003,38386973864499874327928857),(1005,8818336396986193051784),(1006,117106042126360),(1007,707149264137011320),(1009,544988887534264349),(1010,633902378396380561943999946914),(1011,7221384602531700378310817012285462),(1013,9298203974172413624516),(1014,262463237744553761983627837444),(1016,1134986279256858705),(1018,1657385142991986736),(1019,886453928013460644046087569431),(1021,1139534412930949282),(1022,99137562587683271528185877),(1023,1148541614467334303),(1026,14093884498193632993367),(1027,27649843304),(1028,815220260151795797),(1030,103915996954786),(1036,140754602557615),(1043,103915527094429),(1047,968373436022988947),(1048,1531279404347662361),(1055,1153018273174143135),(1059,119989097627488584571437060),(1060,860283745827127432),(1061,114861087508179586827198532),(1062,9445881514501254660255),(1063,15385147566807795408932),(1064,1008926177124515936),(1065,1540287703718486038),(1066,139100905914530),(1067,1477237858892283912),(1068,262470492037476332790507159556),(1070,80273342496888),(1071,3837359660480470450184),(1072,13134824931601100324932),(1077,15385431333716494164053),(1085,633902378211913112409670434975),(1092,792726454290939941),(1096,13134550210373489418276),(1100,1153025970359517329),(1102,5111615405497018927952309720244293),(1104,1153061704957182097),(1106,74357129229057799958372487),(1108,102266460979345),(1112,1540287703718486098),(1113,126451958226998),(1114,846776247090651269),(1115,1720444885033271358),(1116,14093884498192558907423),(1117,1540282755446382614),(1118,14021056788619290386500),(1119,68726255427620),(1120,140204712468642),(1121,1720444882952806462),(1122,3416421),(1123,33249445004552116728627268),(1124,108313439240333),(1125,99517748977817),(1126,3383639),(1127,2810185),(1128,4686035998007330529311),(1129,3416445),(1130,3121505),(1131,131401304367238),(1132,56826191981916165036359704),(1133,990895282651873413),(1134,1540282755446104086),(1135,186922815889428),(1136,3383679),(1137,3137917),(1138,1153018273308360861),(1139,140754468339869),(1140,12617964806318856790047),(1141,1153021021282099345),(1142,13208364209916567396422),(1143,3137913),(1144,140204712886460),(1145,423386199433068564),(1146,12950091770787864870978),(1147,1148505326489878670),(1148,1540298698834763798),(1149,140204712886453),(1150,29319919505397767626555414),(1151,3137889),(1152,6510272597),(1153,13577348634285194215472),(1154,141295700902008),(1155,9445881505700933525661),(1156,3416405),(1157,2892117),(1158,187473242751008),(1159,1720444885033402462),(1160,115465033918161135642271766),(1161,1139548159779504309),(1162,1720444885033402430),(1163,1153061709319864508),(1164,102266461036706),(1165,4612235504316674703380),(1166,689132662241525788),(1167,135802303979668),(1168,846773498512949407),(1169,1540300897388216399),(1170,1724939137671037008),(1171,689132664657707060),(1172,74357498236005668642668679),(1173,103366240968851),(1174,117110606307475),(1175,140754602557599),(1176,707149264204226696),(1177,1148541610709139598),(1178,8560329705974398263431),(1179,119687567288493311217205314),(1180,9445881522749001416894),(1181,1720444883556876350),(1182,4686035992510107934751),(1183,12581165904211053658180),(1184,10939736117),(1185,1026904286045216792),(1186,3579051200253008281620),(1187,3514709),(1188,127554691555464),(1189,3449209),(1190,544992735221399572),(1191,3383655),(1192,1720444883154198590),(1193,38387859348752758043295792),(1194,130307430326444),(1195,544751048198735984964343668884),(1196,1044934630963486856),(1197,115465033918152339079282710),(1198,572025880273813564),(1199,140204712829085),(1200,2150158272886700103058918511525892),(1201,56494339979131811446129343967487238150),(1202,9076843046387410083975),(1203,126457663250575),(1204,881516073602648979636755275844),(1205,3837359660480604667912),(1206,31435650401713008331194376),(1207,9445881522749001547998),(1208,130307430523045),(1209,1477237858892300356),(1210,226505905651792),(1211,188572754493520),(1212,981897982156111924),(1213,77379701879366478315380884),(1214,229256563998780),(1215,194072191909948),(1216,4612235510913610252320),(1217,11990861078954968186946),(1218,12618144951404268347417),(1219,139646433435673),(1220,2793801),(1221,102266460635152),(1222,1135026966690889852),(1223,12617996332616565317651),(1224,208915733127276),(1225,1531270608053510173),(1226,1153061704957239458),(1227,4612172460518827065376),(1228,125352715067446),(1229,32038674276312695781498884),(1230,23623114784),(1231,4612235510914549776416),(1232,1148555905367113890),(1234,609138438938087858917432672390),(1235,186923755413524),(1236,186923755413586),(1237,3121493),(1238,574473397570256365456716374036),(1239,14021056788617746677780),(1240,1477290092405784656),(1242,959353042561581192),(1243,14094159245809590157422),(1244,4686035991410395021332),(1245,4612235516961259929620),(1247,3984965147614192730144),(1248,1477236208819634246),(1249,9408830389920510238877),(1250,32644834507279763107266628),(1251,257515709270439689015296950280),(1252,8117414155483744444549),(1253,9335097462319832473764),(1254,25692699076967891776733192),(1255,12752126013),(1256,9408947493956786569375),(1257,855787294636171429),(1258,9445881522749001547966),(1259,711616573504430103),(1260,7822131125819473125460),(1261,8560320698775009263749),(1262,9260828528287299371040),(1263,8117414156583860076691),(1264,12654961887705280823366),(1265,63475173286816934754680979),(1266,9408947493956987871391),(1267,3579091736498079531030),(1268,140750240473255),(1269,8265069183311872639112),(1270,1040457421158686884),(1271,186926976639058),(1272,208915598884965),(1273,23623114846),(1274,113260906021007),(1275,1044961022799618212),(1276,4612172462718186045500),(1277,4612235505416387600413),(1278,113260906135695),(1279,12618144960200696913945),(1280,13208364209916567248966),(1281,124825649627337670324174870),(1282,83571004317720),(1283,13134824933800324931682),(1284,1531271707766267929),(1285,13208620918393929523301),(1286,13135149190774271000644),(1287,1477237857079926792),(1288,1540278906819895303),(1289,77681158607051135160295560),(1290,1720444884832018526),(1291,3137895),(1292,8707903660214080315556),(1293,1535784652907249672),(1294,14056905430107817787460),(1295,107606942200102011332231188),(1296,1148522921024987298),(1297,14020683044826941161532),(1298,1143980282425827359),(1299,1153061704487477410),(1300,45944494352641873015996440),(1301,2535571103424878000936832075251758),(1302,1062975421308764229),(1303,4685936913318104317974),(1304,1134990677303566391),(1305,139654017376430),(1306,138548666663033),(1307,135802303979684),(1308,14093884498192089145375),(1309,1607845547359404080),(1310,1535796200598241340),(1311,1711436586065633340),(1312,1148541612185690274),(1313,1148557009174192318),(1314,8781505959233355767953),(1315,126037453485805520191922244),(1316,3088727),(1317,9445872512250003554485),(1318,25703686248),(1319,4464580491881843671062),(1320,4464580491881843695638),(1321,75564874335441879278280861),(1322,4686036011203080994878),(1323,1035944471051493460),(1324,1139534412930891924),(1325,124807187701924),(1326,1652879341253935148),(1327,1477237856945709064),(1328,124806717800596),(1329,77380661420849018577494191),(1330,13208364209916567281702),(1331,8191210148874180280465),(1332,1031423832416747653),(1333,13208364209916567396390),(1334,544992735355641876),(1335,13577375654783514107952),(1336,9408965512753543889007),(1337,9076870068535266394247),(1338,126457663250599),(1339,851250156950986856),(1340,13134644787616005259300),(1341,1040457421158785193),(1342,954848893111279751),(1343,83572548050968),(1344,1148541611380326557),(1345,123153423269941),(1346,1135011022027219100),(1347,127008827703396),(1348,1134993975838171159),(1349,1130533264211607716),(1350,83571004325941),(1351,1135032458745126981),(1352,14093884498192089202719),(1353,12617908287),(1354,6420241645857945133211),(1355,1139540462862303411),(1356,13577299091390624038989),(1357,77078245219249011094184093),(1358,202317321011248),(1359,4686035998008270110752),(1360,1585336894333083680),(1361,140204712845471),(1362,105011816611870),(1363,130307430523052),(1365,9408843898520101027960),(1367,14093884489946423025695),(1368,9445872513899875115196),(1369,77380661434341676591579256),(1370,1004420928095117432),(1371,1711437685778645052),(1372,8191210140077483270291),(1373,17181311037),(1374,1148557009710989502),(1375,53199119352651849338519687),(1376,193520556679200),(1378,4686036001307274756156),(1379,208924121587772),(1380,1711437685778587708),(1381,68916889244808477129744541),(1382,25502392427),(1383,208915598377019),(1384,208915598368797),(1385,9408965508355497582782),(1386,1720444884831576111),(1388,1720444882952527919),(1389,140204713017532),(1390,1603340298196131876),(1391,208915598286893),(1392,13208337187768711176199),(1393,13208337187768912715823),(1394,103915996545052),(1395,13134568226422474448964),(1396,14093884498193162887207),(1397,990910129817288852),(1398,1004420922859765790),(1399,66498779337639292866560134),(1400,990910129816895557),(1401,38388007003775639711367199),(1402,1720444884026376251),(1403,981902380337037398),(1404,9408947493957323702462),(1405,9076798001594171441302),(1406,186923084324932),(1407,1139532215585316984),(1408,193522570109015),(1409,4612235516962333696082),(1410,15385147564608570400813),(1411,13577375652582880043056),(1412,9076798001593164415123),(1413,122408425186410819356295234),(1414,119688342092277903713206338),(1415,13577366645385034596400),(1416,12617949347),(1417,138000857333908),(1418,3080313),(1419,609136625549340423124380074134),(1420,126037194979186909125451844),(1421,99516809453716),(1422,123323420585954960199925792),(1423,1711436585125765173),(1424,208915598770267),(1425,194069507112980),(1426,77380661420849021262217422),(1427,6493970066010503446663),(1428,1477237856945774609),(1429,7895918079571503816727),(1430,13134644787616005505101),(1431,130307430326404),(1432,14610393324560650289196),(1433,12986944721041146249247),(1434,1720444885033345118),(1435,42374132388109497791104689175079125030),(1436,1376361),(1437,23690420328),(1438,544992736026804256),(1439,563016480787832917),(1440,1657385142991847469),(1442,1616862093402554430),(1443,25233924199),(1444,66526963810336),(1445,207266331443277),(1446,3800466176178926116886),(1447,196819494387791),(1448,4058752123909030936608),(1449,193520556310545),(1450,1148548761964495038),(1451,544992736026689568),(1452,8120967200),(1453,193520556285969),(1454,9335178527112722612397),(1456,1477237857079992337),(1457,4685936913318305644566),(1458,1603340847884836900),(1459,436899197472735254),(1460,1585320400517308441),(1461,8117526774613701533830),(1462,1585320401456848913),(1463,3579060208550902226973),(1464,9335178530960543547549),(1465,1031427680908943508),(1468,2924853),(1469,761192459732680849),(1470,13208945174268498165830),(1472,22079807592),(1473,8560081976655523029127),(1474,74357129229057803783684231),(1476,14363033697),(1479,1049408540555288636),(1482,138554371571901),(1483,38387453493361538668937248),(1485,2793593),(1486,544992735221399620),(1487,25233924197),(1488,1031423831812808851),(1489,959366238378950809),(1492,139654017433777),(1494,9408911461862038323398),(1498,208915598884941),(1499,981897982155882520),(1501,1711437685778194461),(1502,16040902799),(1506,13134550210374361849892),(1510,1585336894333050960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720464,get4 s2720464 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720464 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90441584190359 0x1c43e3881f0f56 0xfc00d84970956 0xaac0ff832e80e3) (w 0x40409c8a77035b 0x6c52a8a510612 0xe6e01f828700e2 0x2a2409c879d0359)) (q (w 0xaac0e481b70202 0x6dc32e87fb14a2 0x227452f41ad8556 0x2dec21a80550eba) (w 0x40446686950272 0x171c528870f0e32 0xe6c0d682f7080a 0x6b601f828700e2))) (q (q (w 0x81a1cdcb110ff5 0x6b21e6c1e900ce 0x81420041ad8832 0xc242b7832f03f2) (w 0x20520fcca55121e 0x20ac12087ab022a 0x7e63e381f9040b 0xb54102895d0035)) (q (w 0x10d41b4874d03f2 0x40446688e10272 0x10142e38a510e1e 0xa1c038865d0f8e) (w 0x10640d6801b007e 0x6b61aa896080e3 0x30e06180cd0c59 0x57a066c5790bfd)))) (q (q (q (w 0x14dc10541f98022 0x10145ce420583da 0x1c1427581e0850f 0x2644168829505b2) (w 0x191c4a7895d14da 0x171c388870f11a6 0x128403884050b96 0x6c143833d094e)) (q (w 0x210c3e5824083c3 0x125c3d6883703c2 0x78601f801b0956 0xe942d181830cd5) (w 0xd3c4918343035a 0x6bc47080c7083a 0x107c4668435007a 0x10d401e80b1080a))) (q (q (w 0x1c443878909119a 0x6c2e38a5114da 0x1c415f876f03c2 0xaec038401b880a) (w 0x97454e401b8036 0x221c3fd8ac705aa 0x17f42ff84970612 0x1c5c46988e10c96)) (q (w 0x1fa42e387110e1e 0x6c40585410a8a 0x13b201ec01b104a 0x27bc38e407186a6) (w 0x24244698acd1146 0x202c20285c70e22 0x6c01e88a7104a 0x1a8c142883c807b))))) (q (q (q (q (w 0x10142a285c70e22 0x6e00d803d0a86 0xf64c982e11479 0x2c628d8a330a2d) (w 0x60e3cf80cb0f01 0x166a0d7c35d09fd 0x26ac4f841e18e46 0x6743dd42879352)) (q (w 0x8c611882e4852b 0x178c16182e584ae 0x172c45b890f0bce 0xd762468a708687) (w 0x15c43bf8a170a15 0x10665de8194874b 0x2172229c1cb1395 0xd0a271c11b023e))) (q (q (w 0x234c39c85e702c2 0x22ec33d86b50d76 0x172c202849711e6 0x22d41e784b082c3) (w 0x1014143434385ea 0x268454d42878b96 0x1fbc52043cf8446 0xa1e00d8287115a)) (q (w 0xcbc13c8275079d 0x1142258c2f5063e 0xa1e217841b050e 0x2172275c3f31219) (w 0x1fec445454380ce 0xd0c3dd45458fde 0x19ec05f81830342 0x1e043f7840511e6)))) (q (q (q (w 0x22ac48085448cbb 0x2172143c01b050e 0x1516051813900da 0x258a1a1c0eb0685) (w 0x1c9c46686ab1422 0xb5451189b90e42 0x19ae2028b7312f6 0x153c44d8a5b1431)) (q (w 0x26e44dd863d05aa 0x129c250866b017e 0x1eec1a1879f0166 0x290445685cb127a) (w 0x11440e787ef080a 0x2afa059c42f0836 0x14dc44d466b80ca 0x172c05f89ad0286))) (q (q (w 0xbd445682ab14b6 0x1fbc44981cf1482 0xa3c07e41438036 0xaac52d82a309fa) (w 0x26ec2f3854f05aa 0x290445640fd8836 0x251c39580fd0b96 0x10140a18183083e)) (q (w 0x1e0444981cf0fde 0x13ac20f40fd8036 0x12c43cf8183034e 0x197445684990f76) (w 0x1e0407e888b02c2 0x21043b784050166 0x6c14388930fde 0x142c2b888ac8167)))))) (q (q (q (q (q (w 0x11440ee836f1482 0x8144a782071136 0x27bc42e86a700ce 0x1e045d0854501de) (w 0x40408a810f0f76 0x106c34f89190166 0x10bc3f78841080a 0x6c1438893039e)) (q (w 0x1a7c48c82208167 0x6c45588930fde 0x3f4480888a81fb 0x2ce14380b30036) (w 0x3f603680670d8d 0x50e12183b50ad9 0x26a20b0c74309f1 0xbdc1cd42059216))) (q (q (w 0x13e401687428487 0x724111402d89f6 0xa1e15282ab051a 0x141a1cdc27b0cd5) (w 0x28aa258c57503be 0xbdc15144eb8aae 0x197608d870a8a0f 0x2ce00d80b31051)) (q (w 0x2c02335c93f0839 0x1c1646686a38d92 0x1852386c2fd0f19 0xd8c3f5473f8b0e) (w 0x16042e080d88e87 0x2dcc52d802c81b3 0x19ae1a9866a8fd3 0x27e23fdc1cf146d)))) (q (q (q (w 0x1852405c551080a 0x57a44ac197177a 0x1fbc2a284dd09b6 0x15161b8885882bf) (w 0x2fc067815f0f01 0x22763708a06819f 0x2d92453cb4514d5 0x9640f948b5837e)) (q (w 0xb443cd85fe84b3 0x128439086470e72 0x280c35a86bb094e 0x15c4245823b06de) (w 0x5d2168c5cb080a 0x81a0c5c9570316 0x202c0f5889303a2 0x62c16a832d104e))) (q (q (w 0x3a426e82d11136 0x1dbc05989fb0f3e 0x1b408085cb0fde 0x22b449e87bb09c6) (w 0x6c445801b0c36 0x142c15a85fe8317 0x1084353894f11c2 0x129c2508111035a)) (q (w 0x15c411d836f05a2 0x18e215ac5cb080a 0x1aba168c279065a 0x6fc29b889306a6) (w 0x7b416882071706 0x19c26d82b51136 0x57c06e885d0066 0x27ec3cf838d019e))))) (q (q (q (q (w 0x172c49e87bb0316 0x222c420861b115a 0x6c05984050fde 0xae442040cf8ede) (w 0x2cc0c5c78102bf 0x6c45580cf0036 0xad616a8a92819f 0x2102067c901019d)) (q (w 0x22c2168c7bb022a 0x27821c6c3f312ee 0x8ec1b788b10b3e 0x191e0d58b528843) (w 0x1eea314c3210c51 0x1f14357c841127a 0x172c3f789fb0f3e 0x1e2e3c5879e8d77))) (q (q (w 0x24643cf82e90371 0x24f435d89fb0f76 0x1062174c7ef0b96 0x21ec30882c70b82) (w 0xc7c25b82791232 0x183a20cc995125e 0x1aee13c83271342 0x1540378a5f0eb5)) (q (w 0xc2415b81dd040e 0x170410f86bb066e 0x23cc44d848d0946 0x454474863d016a) (w 0xa740df84190f76 0x19f431d88cd0d26 0x264c35886a70d5a 0x1e7c54282d501aa)))) (q (q (q (w 0xba44568a81132a 0xa4c2028841050a 0x22ac3c087ef10b6 0x2d600d80b3019e) (w 0x33e20f890b099d 0x10bc20d80b508a1 0x2d400d815e816b 0x222c30e80b58166)) (q (w 0x10bc20d8b890036 0x230451287ba82bf 0x1eea10fc7ef0482 0x9fc0dc875b16da) (w 0x264c3cf88e705fa 0x1ad446689090d92 0xba63f784051176 0x239c17e82750bed))) (q (q (w 0x454059878b0833 0x9043dd815f1082 0x2d4445821f0fde 0x11e43c546bb8036) (w 0x1eec42081150d76 0x2cc445821f0482 0x90600d87ef016a 0xba63dd811505d1)) (q (w 0xbf445681b9092e 0x5b235dc7ef0f72 0x35410d87bb0932 0x90442086bb0f3e) (w 0x6c3f780b50166 0x15c421040b582be 0x5b60df84fa82bf 0x9062cb872309ad))))))) (q (q (q (q (q (q (w 0x17da210c7cb0435 0x12c1c145f784b6 0x81610284ce8707 0x183c35dc6a10f0d) (w 0x202e17e88f08e47 0x175430683df1271 0xccc180879c8c1b 0xcf40d6487b8442)) (q (w 0xccc11c8786835b 0xcf617e88e7122e 0x1c7a479c0970445 0x245c47883b908c2) (w 0x290c306858310aa 0x1fbc35087871272 0x2d440744618b82 0xfb426746a18036))) (q (q (w 0x203c10d82e89203 0xba642084970fde 0x4543c584790831 0x86c10f87bb1082) (w 0x1fbc174888b101e 0x87c30e8450843f 0x224a10fc42f0836 0x22b423082e98a62)) (q (w 0x1a842ef821f120a 0x73c016421f9136 0x203c44984e516e6 0x20a417b85210a62) (w 0x1a8420d889b043e 0x252448c820c843f 0x11862c18a428833 0x8223c5c52f1105)))) (q (q (q (w 0x73c22989190042 0x133a485c4e50d3e 0x14d410f490d8d96 0x14d400d421f8d42) (w 0x87e10f889f0d43 0x248e4a788e103f5 0x2d249ec5290035 0x227c10f880f0a56)) (q (w 0x118205ac21f127a 0x87e42a82fb0f0e 0x2052230c56b0be9 0x73c3f4456b857e) (w 0x203e15e88388fd3 0x2752190c32108b9 0x28ec5b2445d8b16 0x1176306845c927b))) (q (q (w 0x269249fc0e91391 0x252604d809704d2 0x1882380c4c50e01 0x186c31746218a62) (w 0xb1620582c48c5f 0x2c5a4abc52914dd 0xbb41e749618b8a 0xa1e588828685db)) (q (w 0x17a21e7c61b0eb1 0x186419e45e98016 0x13ae29f84ea867b 0x242a2a9c53f0aa5) (w 0x9844a447598a6e 0x8ee295823a84c3 0x24f20afc52b02bd 0x14c42d4490b8a46))))) (q (q (q (q (w 0x18e600686388b53 0x2552132cadd04c9 0x16f421684f5047e 0x11fc15285b70bea) (w 0xc0e18180f90556 0x7e227ac39f0bd1 0x14bc09e41f981ba 0x17c41c38338827b)) (q (w 0x17a65588916870f 0x64a49eca5d0afd 0x5a40c741498292 0x1314191873e9293) (w 0x255606a878e8e7f 0x1e62143c2ef050d 0x14bc3f042ef8a5e 0x25de294882292c7))) (q (q (w 0x135a32ec11f0cb9 0x87c47841e183c2 0x1dc07b817891e3 0x65c1e980aa81ef) (w 0xd6c27e4095812a 0x89c2ce497b8ac2 0x17dc19c422f845e 0x11ec38f45f78666)) (q (w 0x7444ed49a388da 0x174422f49a589ca 0x19ba22fc4a10816 0x1a724d6c2d705ba) (w 0x10dc3b8840b0c42 0x1db42b588408c43 0x277a4d9c2bd0ad7 0xae42b540e581ca)))) (q (q (q (w 0x1e024d9c9b31052 0x26cc3b589bb8576 0x14d42cb456b8ad6 0x3c00983449367) (w 0xe9e1b0835b074e 0xe441c783510a89 0xcfc1a084348a8b 0x1a163428358867f)) (q (w 0x26f617e861d0bed 0x15a4e4c10f13ad 0x102c21b405787ee 0x263a4ebc4a113ab) (w 0xf8c029498f881a 0x150a1bfc37f0a3e 0x2a0c445454380da 0x113c40f49df889e))) (q (q (w 0x20ca4f0c56b13be 0x281e05a89f98576 0x21b250bc54f1459 0x2d44f0881b140e) (w 0x63c263819693c3 0xa0a263c093012a 0x7241514a07857a 0x288e02f875a9433)) (q (w 0x289608a810f0ec5 0x141a515ca83103d 0x1fea283c1b70376 0x231445a47fb85ee) (w 0x36625a80d8916b 0x134c0d8819d0ec1 0x1d840d4873c8363 0x1c3617b870c896b)))))) (q (q (q (q (q (w 0x57e11d85a102bd 0x2dc211dcb110f8d 0x133a0dac47f036a 0x139429d4a2d87e2) (w 0x1efa519c4fd09fe 0x1c2a51dc7a3033a 0xdac3104a3d81e2 0x211e08888468c43)) (q (w 0xaec01187b31059 0x126424b803f0996 0x15042cb47b3884e 0x641ac4a518a7e) (w 0x10821acc38f0716 0xfc42287ad0c32 0x1ecc2138499092e 0x420686808843))) (q (q (w 0xe3c00c80610c82 0x1dbc1b783770716 0x190615d8a0686ef 0x1a062fc84210bbe) (w 0x134a3d9c58704d5 0x171c24b87190da2 0xaf434084210f0a 0x1dec4918974940f)) (q (w 0x2ac0ee81ed07ce 0x1c1c032808d040e 0xa1c0e480fb01ce 0x1d8c197831b0f3a) (w 0x1d8425a819d04fe 0xaec3b582f70606 0xfc3b38785092e 0xaf450386810842)))) (q (q (q (w 0xa1c210876c850f 0x169421885048843 0x205415f84208863 0x1fec5254681850e) (w 0x186417b8aa51272 0x125c24c848d108a 0xfc1438681167a 0x1b641cd89208d03)) (q (w 0x11fc07b80e504fe 0x1e3c26487ad0e96 0x69c143803f0f96 0x108434081ab0342) (w 0x14a43bd40f78a6a 0xa1e20889c28357 0x1ddc07b80231455 0x20da1cdc03f01ee))) (q (q (w 0x141c3e34411857a 0x132607d87068843 0xe6a340c27f065d 0x10ea07bc0f70822) (w 0x113c2b5439b8c42 0x90c07b456b81ee 0x271a07bc03f0ad6 0x16c00f456b87ee)) (q (w 0x70c1ab80d100e6 0x174c1858600803f 0x14c41a986de80b7 0x346231848280e7) (w 0x229a241c3f314a1 0x294a310c31103be 0x22aa36fc5ab0b62 0x241a357c0b50d5e))))) (q (q (q (q (w 0x97c4f4476b896e 0x229e09785488f97 0x16fa483c5c30c5d 0x2072491c1bb037a) (w 0x20024bac81b016a 0x2d4361480181ee 0x231457349c381ee 0x281e1a98ae693d3)) (q (w 0x5dc0ba80270109 0x21618a80cc804f 0x1c1a0bbc275040d 0x1134515c6d9057a) (w 0x2976103803e9497 0x29b624d85770c05 0x1bf2143c46f050d 0x2cc48e46fd8a56))) (q (q (w 0x532537c825103a 0x862175c5d905d6 0xfc0dc82f305ce 0x20d405a88328bb3) (w 0x19c4379855e94e3 0xfc61f88a988abf 0x13aa338c49702bd 0x2b442f386f38b9a)) (q (w 0x1bce2e786f29503 0xcca4f3c36f13cd 0x2cb43c84a85904e 0x2d407b88649513) (w 0x246434f85389527 0x25d254cc2070416 0x1afa4bac81d01ee 0x16541ac4a9b8a6e)))) (q (q (q (w 0x23d425745958aa2 0x6dc0dd8ba2895f 0x1e4254ec7c711eb 0xf8c3d24aa9878e) (w 0x1e960cb85c307ba 0x142a021c0c70085 0x1fba063c1e306e6 0x1c00886d90576)) (q (w 0xb543544aad801a 0x242411d8ab1883e 0x171c2a68711017e 0x1f1c3b38ba30faa) (w 0x15363f981bb036e 0xa9c11d80bf1561 0x24243e381b70376 0x15320ddc5c70e22))) (q (q (w 0x10843f78aad0a5a 0x253c5a7423b955a 0x1536526890e8843 0x15b40de81b713ed) (w 0x6f40db821509f2 0x243210aca9b037b 0x19cc139476780e6 0x284139490d8422)) (q (w 0x1d9e1f9876693ef 0x9ca556cb23099d 0x93c2cb42738cea 0x2ac615e885c8ceb) (w 0x13aa55fc30b15e9 0x155c45e4ac38622 0x285c57e48bd869e 0x4a42234ac79642)))))))) (q (q (q (q (q (q (q (w 0x44e15e8112959b 0x6f629081bd12c5 0x1f5442e82930376 0x1fcc0038011001a) (w 0x8543f041bb8a0e 0x171c38888d3147e 0x141c0de82d50fe6 0x34008800710ba)) (q (w 0x103c2e289230b92 0x44c11d41bb8376 0x1c42e81bb0db6 0x28aa089c00d0022) (w 0x44003885d11ea 0x6f400d86c3001a 0x44003885d0a0e 0x44c58841bb801a))) (q (q (w 0x4400381bb0dae 0x1aa44a64113801a 0x44c4a0870a8377 0x34008800710ba) (w 0x44e1d6870a8023 0x1afa0dec4c3088d 0x214210ac4fd039e 0x111c3d7844d093e)) (q (w 0xe5c1ce83470746 0x21721d6c42f0692 0xe7422688510f86 0x123400883970746) (w 0x1ebc18986d88a0f 0x1ff421147c3885e 0x19bc4f98b0b069e 0x192c3fa85970456)))) (q (q (q (w 0x1c5c48486950da2 0xc442b887110e32 0x1b6c2e383f30616 0x217436185350db2) (w 0x113422585c510a2 0x1af43e18507088e 0xe741a483470676 0x1f0e00883970746)) (q (w 0xde23f0cab10db1 0x98c2c646838d06 0x1c1a3f9c51b0a2a 0x1f0e3e187078fc2) (w 0x1fca00ac2f50029 0x1dfc36d85c5171e 0xd2c2f3872111c2 0x17e4008839d068e))) (q (q (w 0x1b1c42e85cb0f86 0xaca3f0c2d505ee 0x1ff6290852f0fd6 0x27c42a782150565) (w 0xd141d1834b0bc6 0x234c0088397073a 0x172c3fe85c70e22 0xe741a2834b0d8e)) (q (w 0x217400883970746 0x1ff6525885c842b 0x1b0c360855300e1 0x2edc35f844b14f6) (w 0x1b6438882bd118a 0x171428a85210b8e 0x174c36d856f0af2 0x180449d86030b3e))))) (q (q (q (q (w 0xd141a3833b0696 0x21743e1895114da 0xe5c1ce87fd10a2 0x1182038c0110746) (w 0x16ac2d884851432 0xeb422583430ff6 0x1b6415e8bb70d7e 0x1c4246849f0f4e)) (q (w 0x214410a87e110ba 0xe8c1cb839d0ffa 0x2d1c36d40718022 0x1cd44a5885d0b8a) (w 0x1fcc36d421580e2 0xd1c1a585210a52 0x8542e38011073a 0x1cd44a5885d0bf2))) (q (q (w 0x1c642e811300e2 0xacc0ce801516e5 0x1c74363813d16ae 0x14d415d870b0d7e) (w 0x217442886d907e6 0x111c22687af0266 0x10bc1a483470a0e 0x441cb83a3073a)) (q (w 0x1c1c03886d30b86 0x1c618f8680802b 0x7c2089c1a716ad 0x123c26741f183ba) (w 0x2a6c36d421587e6 0x1fac343835906de 0xace1598557126e 0xd2c4f885e3099e)))) (q (q (q (w 0x6c1a2833b0d7a 0x1a5438888d30a6a 0x1b1c58a87190da2 0xe7400a8af71386) (w 0x217400883a3072e 0x113c428434387e6 0x6c3618343068f 0xe7400a8af70a6a)) (q (w 0x217400883a3072e 0x154415943438e0e 0xcec35e834b0bd6 0x234c29a801b068a) (w 0xfcc26786950e22 0x1b1c58a87190da2 0x5457b885d1386 0x441d18397073a))) (q (q (w 0x9b418f832e8567 0xacc16a85e10b3a 0xfcc26784990f4e 0x192c38c86d10a6a) (w 0x172c3698b150e2e 0x21744e186c70686 0xe5c1ce801515ee 0x1b0c1a380110746)) (q (w 0x2bdc42e85350036 0xe8c1cb839d002a 0x10e200ac7070022 0x262437e42b38b42) (w 0x179219dc405083a 0x167c335434385c6 0x234c35c43478b42 0xd1c2f143498e22)))))) (q (q (q (q (q (w 0x1a403186d68697 0x168c2d3891a872f 0x10721cec635053a 0xe8e48488c51122) (w 0x2b605683d70149 0xeb624a83e911f9 0x22b2230c5a3147d 0x15642f54507930e)) (q (w 0x8c3c445d385c6 0x1e144568871089e 0xa722f0c8130a0e 0x1b8c31d872908c2) (w 0x11862a88b650dce 0x12222f2c2f71729 0x281a244c395073e 0xfa31ac7270dc2))) (q (q (w 0xd1c581466b80da 0x48c08e870a8d7b 0x19863308b0c8d7f 0x15544ab822716c9) (w 0x1b064bf84ce844f 0xd2a361c81911c9 0x169450e46358c6a 0x1b6614880bc8da7)) (q (w 0x17602e80590c4d 0x113c40e801b1035 0x14dc01f46db889a 0x9bc1388a888dcf) (w 0x16742cf85cd0b9e 0x234c462855113e2 0x1c1e38b864b0e22 0x25e238ec36d0359)))) (q (q (q (w 0x183225dc4bb0982 0x1c8a3c4c5c30d76 0x1e22391c6190b86 0x68426b47898c32) (w 0x23bc30147a7893e 0x1f0e1a7841c8f5f 0xe2c1c8803906f1 0x1f8624d890086f3)) (q (w 0x23842f182e5121d 0x1c4438782c311a6 0x172c2e38a5512ba 0x207c4bb86da85cb) (w 0x254a3f5c1ed1052 0xc243a4849f07f2 0x20b4136827f0f56 0x1ee447281b90666))) (q (q (w 0x1fce41487c7104e 0x253c34a83e706ed 0x1c6413f80ab119a 0x1b142e387490e1e) (w 0x3fc225881d12ee 0x4b4001800b02b6 0x20540f688230092 0x19c09c87eb1052)) (q (w 0x101c38e47eb809a 0x108c284871d8812 0x1c44484851d083e 0x25dc2e3870f129e) (w 0x209409c80bf123a 0x1340ee80670066 0x1fee41481ed1046 0x1fea3fec40516dd))))) (q (q (q (q (w 0x2bcc41547eb8fd6 0x239c29083090f56 0x9d420c83370f8a 0x1ee43f9882d043a) (w 0x1fac03388290f8e 0x23c3d9807a8fe7 0x1d240d18b568f67 0x177c30f831d0f66)) (q (w 0x1ece1f988290996 0x171c1d7849f0f5d 0xcbc41683090f5f 0x1ecc415870d0c32) (w 0x2482386c8290f1a 0x28c18d80971292 0x148438687ab0cba 0x84c10e82750832))) (q (q (w 0x1fac03380030f8e 0x8763c688230fe6 0x187c2b0848105e1 0x18e453784c30976) (w 0x209c19782790146 0x20a220cc7c70f1a 0x1eac0d183f316ae 0xcbc13f87490832)) (q (w 0x209c41187f30996 0x25dc3c687c7043a 0x1ebc3d5421d9052 0x72c3c3879d105a) (w 0x874184832b040e 0x208c3f987eb00ce 0x20a44bb878d0f8e 0x1066398820c843b)))) (q (q (q (w 0x19c001821d0a72 0x14dc49a421d8fd6 0x24244d344bb89ca 0x20a429a85c70e22) (w 0x4e405f84bb1042 0x14d4059881d0246 0x18e60338829104a 0x68c164470d843a)) (q (w 0x9fc25d8749103a 0xc414820d0832 0xe6a164c0670fd6 0x231446687c906ae) (w 0x293c388870f0b4a 0x208424c882b0b8e 0x112c29b881d12ea 0x1eac08085350592))) (q (q (w 0x206c48e80a30272 0x209440b821d0e1a 0x1b6a10ec0671052 0x87440f82c98a6a) (w 0x14d4414421d9052 0x9fc36287488833 0x1fac0338829041a 0x222442744bb843a)) (q (w 0x171c2a8827f0e22 0x25d4362882b0e92 0x208431c881b0896 0x19c41484bb0a6e) (w 0x12ee20c821d0fd6 0x1b141f983771029 0x253c466821d025a 0x171c38c86950e1e))))))) (q (q (q (q (q (q (w 0x207425d88230832 0x112c07f44bb9052 0xc00581230272 0x12ec36d881e8017) (w 0x19c41484190016 0x2e5a005c21d02b6 0x152441440ff8626 0xfc455f8790843b)) (q (w 0x15c427082270962 0x243c2c784ce844f 0x12c6037803e87e3 0x1e4225dc9e90df5) (w 0x67434d45498926 0x18e6225821c8b1f 0x1dfc53682270ca9 0x209440b83af07e6))) (q (q (w 0x2c92113c9511046 0xd8457545db8bb6 0x17bc133896e8db7 0x2cca2f7c5d50c1e) (w 0x17434e470d87d2 0x6e4038861e80bb 0x10fc221861480e3 0x148c25d8598887f)) (q (w 0x14dc22944438ae2 0xedc1b1445389ca 0xc5c10143638052 0x16943fb42039152) (w 0x253c466843b086a 0x13ec4ed8344876f 0xd140eb8014868b 0x75c1af84fc868b)))) (q (q (q (w 0x15960ea85648977 0x38e07180f50029 0x13da07ac36309f9 0x6c40e4731874e) (w 0x21f23d7c81b1052 0x13223d9c86d016a 0x3c442e44c981ce 0xb0c11847c981c2)) (q (w 0xbdc30e887a8463 0xa9414780148587 0x1e1a3f5c2ab03ae 0x2df430a47f38022) (w 0x243a3fbc5c90b3e 0x65212bc8b704ae 0x14dc4d247fb828e 0x132607984c89027))) (q (q (w 0x28623acc0110eb1 0xc5c175481985e6 0xc5e23c89bc85d7 0x157a23cc4c50f49) (w 0x14fc118455f8a7e 0xeb61b583ac8463 0x1dc21d1c3530745 0x12640d8453f867e)) (q (w 0x164e2c985948363 0x65219fc33f0735 0x2400a439b858e 0x29ec0e781608b2b) (w 0x13ac4c8416189ca 0x3fe24f80fe8ee3 0x65c1f282670b11 0x2e2133c12706fa))))) (q (q (q (q (w 0xf0c48740b9878e 0x200440843c3878a 0x21bc350887e878b 0xe422c4c44f089a) (w 0x2ec0ca4391951e 0x231450f47a5832e 0x253c50548019212 0x1a7c48c820890a3)) (q (w 0x1a84455487b839e 0x224615e88429113 0x2632102c3f30409 0x65c05584bd0762) (w 0x1b1a472c095014a 0x2232473c123023a 0x8c40848ef889e 0x19b2477c8ef0996))) (q (q (w 0x4845bd453f8a7e 0x6a40ce875d0f7a 0x21fc57283f316ae 0x23bc43785351112) (w 0x1fc45d0839091eb 0x14d402a806f01fa 0x22321c8c8ef10de 0x21fc155844d11ea)) (q (w 0x1fc6477886f1112 0x14d409c8b810721 0x21bc444887f11ce 0xe463f881cd11de) (w 0x22ac1c885891119 0x23418f88e48723 0x6743ae87bd04fe 0x1e84363869b0352)))) (q (q (q (w 0x14d4226888d01d6 0x3f407788e71156 0x222443f839101be 0x6b207ec8ef10de) (w 0x1f84204c4070812 0x242436889ef0846 0x22bc2e387110e32 0x2234455853501fa)) (q (w 0x37c3638033089a 0x228c1c880bf01de 0x23bc437888910fe 0x108c204841e81fb) (w 0x3f607e88108723 0x2c72204cb9b0721 0xb922c4c4d3091e 0x117c269895d02ba))) (q (q (w 0x125c38c86d11296 0xb9624e890082bb 0x1b442f385eb0de6 0x117e388871911a6) (w 0xfe61fc81a309b1 0x1b44267835d0b35 0xd7638b864b0e32 0x25f2363c34d14f1)) (q (w 0x18523aec6cb0b42 0x179a2c5c58b1342 0x8c62e589910462 0x2da23d0c58304d5) (w 0xfa426b47bd87e6 0x2d1c524848a87d3 0x133c1d585e28fe3 0x2046498870a8757)))))) (q (q (q (q (q (w 0x14ea446c10b0875 0x14ee27b84fd03a2 0xb7e21182df10ad 0x1bd41ac836f0afd) (w 0x123c49b86690d0e 0x26c427b46f5892a 0xebc2e284e50a2a 0x16843e143af8ade)) (q (w 0x13a41d786550bfe 0x254431c881b102e 0x27dc42b43af87e6 0x157c108834f0ce6) (w 0x1fd44d9822b0aa6 0x136426784910bf6 0x13aa108c7e107e6 0x84426789910922))) (q (q (w 0x1b4432587e107e6 0x1c6438b88d30d2a 0xc4420c85c70e22 0x207c40b88250616) (w 0x20a440a86391036 0x187c16a81b88423 0x13de2fc85df12ba 0x27b43ce89d30a2d)) (q (w 0x86c229856f0bda 0x13dc4158655075e 0x89c2e284e50a6e 0xd341a783530cee) (w 0x127c3d5812105be 0x205c3e383f3099e 0x2314484881b0ff2 0x192c34a894f0e22)))) (q (q (q (w 0x1c3c47089510e2e 0x1c6436887e10422 0x205445386390b8e 0x20a429a881f1052) (w 0x1e6c0ec8ab68423 0x1b4432583ab09d6 0xc2c18888d30796 0x1c3c38c871702ba)) (q (w 0xfcc58a8a550e22 0x125c40b88250a6a 0x20ac41488150b96 0x207c108881d12ea) (w 0x1ea4414415d9052 0x76640f83ed092a 0x15409c80e11479 0x1ebc2678433071e))) (q (q (w 0x20a4217853507e6 0x207c08086d10d2a 0x1c643fc821d0016 0x1974311870a8423) (w 0x15d45da86f48437 0x208c3a68a030566 0x20843c6821b1026 0x205c41287070352)) (q (w 0x1fe410e800b03b2 0x2d5c00d87af0422 0x233438888d30a6a 0xc7c24686950e1e) (w 0x1b4426784990f56 0x25d44158b150e32 0x207c41483f3085e 0xada10dc15d105a))))) (q (q (q (q (w 0x1bcc1ae824b049a 0x179c2f585a30b92 0x1c441182d50b82 0xc7c10d874906ee) (w 0x192c26784990f56 0x23344a786950da2 0x1c5c108867d11a6 0x1c6c388870f0e32)) (q (w 0x1f1c1f98b150a6a 0x5744168815102e 0x20a421789751056 0x1fe409681d9103e) (w 0x2ae409c41d9843a 0x109a108c65d0e16 0x86e414881f0832 0x89e4148b59103d))) (q (q (w 0x936090831f08f1 0x2b403b86bf1021 0x6743a4878d04fe 0x20b412687ab07f2) (w 0x171c38c86d102ba 0x207440f82270832 0x874005882903b2 0x273c22f42df8ff2)) (q (w 0x1ec04f8249063a 0x6743a4878d04fe 0x1b4440b87ab07f2 0x207c20c85c70e32) (w 0x2304415800b1052 0x574416821d044e 0x27e16f87c70ff2 0xb540d480710e91)))) (q (q (q (w 0x2fc07481bb0f1a 0x48418f81390422 0x206c2468829013e 0x207c0ec881d0896) (w 0x20ac00584190436 0x20b410e82271182 0x1c63e387f902ba 0x1c2c04fc3691611)) (q (w 0x154036838f0d7e 0x1c6434a800b00e2 0x170c3fc84190b8e 0x874246815d105a) (w 0x133441481d9103a 0x2e40f821b044e 0x2e00582c91051 0x1c63c8879b0199))) (q (q (w 0x2e414800b114d 0x2432066c39f0bb5 0x5762cb859b0456 0x259a0ecc0c50fd9) (w 0x284c406421187ba 0xff41e984f48437 0x18c05580a50762 0xec4043421d811a)) (q (w 0x84c13b88490156 0x21e42bb84088427 0x1022113c03310c6 0x21e411385fd0056) (w 0x3bc36b8033017e 0x238413685cb01be 0x171c38b864b0e1e 0x26da015c0f310c6))))))))) (q (q (q (q (q (q (q (q (w 0x234c2f3822705aa 0xac2e385cb0e22 0x37c07786d7017e 0x7b443d402b81e6) (w 0x14bc401887710ea 0x89e3ec85210a52 0x1b5c1138a4d0055 0x29a015c0df01de)) (q (w 0xa041fd8091072e 0x11ac12d8af7010e 0x90c199830108ee 0xbdc30e82210bee) (w 0x3ac3ec802b01fa 0xae06f80ef0dae 0x2a043c80d0015 0xbdc00540918d3e))) (q (q (w 0x3dc07e8a30814f 0xc6c41342219086 0x230c12a879a844f 0x9f43ce87fa8457) (w 0x12fc55542559152 0x264c2d0898084ef 0x1364365890905c2 0xa0608d801484fb)) (q (w 0xb2643f888910dd 0x7ca066c4b90199 0x168418241f384be 0xaaa16fc4970cf6) (w 0xbdc56d88fb12e2 0x64c1f0818e85ef 0x220435088708603 0x1e543508792872f)))) (q (q (q (w 0xebe17081ba8757 0x1c3c470849f07e1 0x234c4c887190da2 0x1e421e9c5c70e22) (w 0xb2218ac30d062a 0x1e0a110c87f0442 0x74c37643e181fa 0x295415a895c83a7)) (q (w 0xfc65498872856b 0xff20e8c1d1007d 0x12f40a443d587aa 0x261af80088293) (w 0x1af21afc9ab0695 0xf521fdc5510a62 0xd7c41843b18762 0xd4c369435f8aa2))) (q (q (w 0xf562a8834b07f6 0xaa2068c0d102e1 0x27520b8c28f01ce 0x234c42542a9891e) (w 0x2c6a1fec551118a 0x10ea204c00b01f2 0x1b0220cc11706e2 0x1b4458044278b9a)) (q (w 0x992229c7390867 0x1b4a22fc951037e 0xd4c2a886b90a62 0xd1c01e447987f6) (w 0x21aa01ec5310aa2 0x48c00a43478a62 0x157e4b4800a89ef 0x127c189819d0609))))) (q (q (q (q (w 0x22845108898860b 0xa96152800a8b47 0x16522edc10f1655 0x2e5a007c013001e) (w 0x137c43040138aee 0x16560f689350416 0x18e629883531631 0x19762c084bf12dd)) (q (w 0xd7a339c89d0e4d 0x2b0c2ff435f8a62 0x1dbc39587390bc6 0x23844a38abf0b96) (w 0x120400746778d4e 0x11ec007447188e2 0x190c342446d88da 0x2cd44718ac888f7))) (q (q (w 0x19ee2ab879a8c87 0xd6217ac2f50015 0xa8a1acc5510aae 0x3fa0eac1d505e6) (w 0x125426740ff8ae2 0xdb41e843ed87da 0x130c092862287a3 0x131429e4623863e)) (q (w 0x1a1612581e68a7b 0x1a7e2bc8ad90b35 0xeda1e2c01b0789 0x3e400543b786de) (w 0x176082805c81f3 0x2a075c0eb0015 0x2b542cd4105851e 0xb0c3d8428f8af2)))) (q (q (q (w 0xb0e3ea829f13c2 0xfc416188c110e1 0x2e2407b87d5085e 0x3dc2ef842f078a) (w 0x1c3c47088cd0036 0x14dc3f442c38b8e 0x1ac439689ae878b 0x7260e4800a8d73)) (q (w 0x2a35ec8cb0015 0xa9c00542a38546 0xb9e173800a854f 0x2a179c2f30015) (w 0xaac00540f381e6 0x37e06f800a8557 0x2a073c0e70015 0x3ec00540ef81de))) (q (q (w 0x7360e6800a81f7 0x2a183c293060d 0x73c005428d851a 0x75e0eb800a839f) (w 0x2a0edc29303b5 0x256400542938542 0x1afe534800a8543 0x2a369ca5b0015)) (q (w 0x291c00546d794c2 0x1c1e3a2800a8deb 0x2a385cacb0015 0x23ac005473991f6) (w 0x1d26577800a8e8b 0x2a3a6cb730015 0x20bc005478d9226 0x1e6e5b5800a8f2b)))))) (q (q (q (q (q (w 0x2a3b2c7650015 0x247c00547a99742 0x8e011800a8f57 0x2a3d7c8090015) (w 0x236400546458c8a 0x1da63b4800a8f87 0x2a3e3ca370015 0x4f400543cf879e)) (q (w 0xbb6176800a827b 0x2a3f6ca410015 0x90c00547f9944e 0x202652c800a8487) (w 0x2a181c3030015 0x1fa400547598eb2 0x203640c800a8fd3 0x2a2ecc5d90015))) (q (q (w 0x179400548119532 0x204e496800a8bcb 0x2a25dc4bb0015 0x15940054345868a) (w 0x5860b0800a8acb 0x2a264c4c90015 0x1fac00540e381c6 0x205643d800a8fd7)) (q (w 0x2a07ec0fd0015 0x1bb400548179626 0xae015800a8ddb 0x2a1f0c3e10015) (w 0x86c00542218442 0x5c60b8800a8437 0x2a0e9c1d30015 0xbdc00548199256)))) (q (q (q (w 0xd1e1a3800a85ef 0x2a2d1c5a30015 0x75400546398c72 0x2e1e2800a83ab) (w 0xf1643e86af1159 0x29c401f82bb0485 0x206e15e88348d5f 0xc5625684a50629)) (q (w 0x18e443a8a770e99 0xac29a8b150e22 0xaec3ba87ed072e 0x1f6401f8835057a) (w 0xae35782c910c6 0xf0e1e180b9071d 0x3a22dc45b095d 0x20d2237c46f08fa))) (q (q (w 0x2d43d8447d8576 0xa342df46af81ee 0x170c57d45bf8bba 0x207615e877a8fb3) (w 0x207e41982bd0ee5 0x266a410c2bd1065 0x213c1fe8ad1003a 0x29c2411c55111a6)) (q (w 0x2d4444482581ee 0xeae1d5879e816b 0x85c3ad898b00f1 0x111c090815880f3) (w 0x113c0114217859e 0x154431a48039006 0x1b8c27846358a56 0x133c47f8aae9053))))) (q (q (q (q (w 0x20b60d4827c9057 0x4aa417c02308a1 0xac228412b851a 0x20d2401c87d1006) (w 0xfa2edc9c90bb6 0x16b457c4831839e 0x212e07382a69093 0x218646688e11221)) (q (w 0x10d2431c27f007d 0xdd4466894f1402 0x58a1bac4950ae6 0x125c48841638cae) (w 0x19ba32bc8e1119a 0x2e5a435c62b00b6 0xfac2cb487587e6 0xa3c125809c90ef))) (q (q (w 0x1c3c470894f0ae2 0xe4204ec7170c96 0xecc068424b8066 0xe42068c48706c6) (w 0x6fc27840438086 0x167c50685f48767 0xf0400744f18b92 0x21e623b846b0722)) (q (w 0x21f243dc275007d 0x11243ba485390a6 0x113c15c878101ee 0x26ec22687b29103) (w 0x220615c88810576 0x2204121c243007d 0x14843f487ce9103 0x29c15247cf807e)))) (q (q (q (w 0xaaa444c1050fd3 0x15bc1f24899839a 0x22760e6803e87cb 0xd4c29388290d59) (w 0x2a9c2f94527934e 0xbc05a45f18be2 0x1ac032885c805f 0x72c01f45f3807e)) (q (w 0x179a414c2470397 0x1c342a448a18b9a 0x26841ae44d389a6 0x24401088148a93) (w 0x14dc15080218a6e 0x1c3658f866e8a6f 0x5e240ac1a9132d 0x1a8441a40d181a2))) (q (q (w 0x27d40c748a39066 0x220441a43018602 0x22a649285fe914f 0xfa086c10d0c01) (w 0x112c40148af8046 0x2366107803e9197 0x98c30a84410271 0x1b413a8207102e)) (q (w 0x21c3c3803f039a 0x170c077800705e6 0x239644c803e91c7 0x2392471c0ef11c6) (w 0x220a472c0ef014e 0x3bc15581d70f5e 0x1b413a820e91cf 0x220c01f852103ae))))))) (q (q (q (q (q (q (w 0xb5404387af12ba 0x223c47280fd11ce 0x200c432888b11c6 0x200c22680071196) (w 0xfc3838882800f 0x238e17a82aa841f 0x1fa407e813d041d 0x113438480df020a)) (q (w 0xfa003c803000e 0x1c445420f8392 0xfa003c803089a 0x12943c8470980ce) (w 0x27416d82e3095a 0xfdc4ae854d1696 0x15c429485cb0b8e 0x12b60f6803e894b))) (q (q (w 0x29c39c83b915b5 0xfc00588828fd3 0x14ce2968533110a 0xa92472c8311105) (w 0x1c2409c48e78b76 0xa8c100859491d7 0x2464441828d06a6 0x2314384803f0016)) (q (w 0x14cc19785c70e22 0x1656432888b001a 0x7bc01f806702ed 0x23ac2ca80870526) (w 0x19ba0bbc123001a 0x234c3158ad10ba6 0x6ec38880d3018a 0x3f43cb8249162a)))) (q (q (q (w 0xb5405382f5010e 0x220a0f7c8870ede 0xfc48c8091068e 0x7bc19785c70e22) (w 0x340bb88850a5a 0x5de432888b0066 0x1ed425285f101f9 0x2441668753111e)) (q (w 0x246413f89950372 0x221c3b7832b04f2 0xa8c1a983b283df 0xb36048828d1106) (w 0x123430481fb111d 0x16f40ee8051088e 0x72440687c71022 0x253c47082cd0446))) (q (q (w 0x171c388870f118a 0x3ac3cb81ef0672 0x48c00680670272 0x7be01f85011116) (w 0xdfc19589951751 0x3436982070a3e 0x200437f41fb83da 0x220c05f81fb037e)) (q (w 0xfc033800b0272 0x7bc44285c50702 0x222c29981770246 0x200447241ef90ca) (w 0x6fc3848139017e 0x7ec1e6803e83f7 0x7bc12d85c70e22 0x222c29981770246))))) (q (q (q (q (w 0x200c465800710ca 0x14845c1803e83df 0x1e1c12f888f12ba 0xbcc043832701fa) (w 0x5dc0f782d5014e 0x3446588031116 0x1e401844d000e 0x363af86c50f45)) (q (w 0x74a0bbc0eb11c5 0xcac0cb41d385e6 0x1eda0f7c08d043a 0x28ca0fdc7990b1e) (w 0x37c444425b8a9e 0xb360eb86ec84bf 0x874192808f0425 0x2302031c00300c6))) (q (q (w 0x2ec27b408f8022 0xa342ee82d30272 0x1e1c197891903fe 0xbd40bb88990392) (w 0x1852109c01101d6 0x1104043832d0fb6 0x1b444c8787102e 0x48c00a81d3039a)) (q (w 0x443fc85c3023a 0x160c2c38384839b 0x74e2e18615088e 0x123426180a91679) (w 0x554126800e864b 0xefc19281d308ce 0x21c19480830ad2 0xffc00882f305ce)))) (q (q (q (w 0x543ca84170996 0x1e1c19740838a6a 0x20c15581c903fe 0x1bc00a870706ce) (w 0x73409c806700da 0x1fe40478213090e 0x1b626580230022 0x170c2df851309cd)) (q (w 0x14a037c5dd051a 0x16e421e8935177a 0x17742e1861500de 0x130c25c815280a7) (w 0x7d4100805280df 0xb4c037828d0546 0x2464048828d0bba 0x752029c011065e))) (q (q (w 0x14429c84470b7a 0x724150820703da 0x170c3f986090656 0xa4c19683cc80df) (w 0x19c0378053010e 0x3bc06f80150246 0x84c00887f900da 0x14e003803f1006)) (q (w 0x1aa444b89a910e1 0x48c0d9406d92ba 0x97c0538899002a 0xa843ab820680df) (w 0x19c00889210392 0x3ac0548b588107 0xe8c4ec8a3a811f 0xfcc0fd84d9099e)))))) (q (q (q (q (q (w 0x6fc38887190da2 0xa3429a82a30b8e 0x9fc19780630122 0x132c01180a7011e) (w 0x97c077801501d6 0x23e13f821c80c7 0x158c36980f5048d 0x4449080830392)) (q (w 0x295c3fa4083814e 0x1f841f740df90e2 0x100406f84230722 0x13d40cb858d0096) (w 0x192c2678a51091a 0x1c6438b89090da2 0x171c0fa82010e22 0x24414685350546))) (q (q (w 0x9b4195891904ea 0x18c0dc83f30106 0x3ac00a80330246 0x97c03780bf01de) (w 0x442658023014e 0x225c1e987b68097 0x2c2031c0df0f5e 0x5dc47381f50402)) (q (w 0x17145ab80a901d6 0xb9c0dc827504fe 0x132c025861f1232 0x18dc03140a98022) (w 0xfcc0dc85350152 0x9b448c82e70122 0x12c07e861f0022 0x1b2031c4cb0046)))) (q (q (q (w 0x171c38889091576 0x1b626580230a6a 0x1d143df8a3b09a5 0x342e785570ab2) (w 0xa244ae85e70bd6 0x1c4438c88d30da2 0x132c30f80110b8e 0xb5404382490a6a)) (q (w 0x1b40e781770672 0x187c008876f00c6 0x14c02580fd0996 0x360038803007e) (w 0x22b4025c4791125 0x34265802310da 0x1f2c0434053800e 0x204418287bb0372))) (q (q (w 0x1e7c2e588410a6e 0x5dc456861f0a86 0x177c02987a9039e 0x1c00680110996) (w 0x1eec0ce80fe80a7 0x5dc00a879f0106 0x73c166889b1232 0x29c00887590122)) (q (w 0xfcc265802304be 0x1e7c047867e80c7 0x1eec07780eb002a 0x1364267849f00de) (w 0x18c44983470d96 0x21b445683f31082 0x14c07e80a704be 0x1c00684cb0046))))) (q (q (q (q (w 0x7bc3a240239006 0xccc14686dc80a7 0x18e0bb86bd0672 0x1d6c0d483f51301) (w 0x2172034c04f00d2 0x157a036c11d0246 0xfa037c6ab0dc2 0x98c52e40238046)) (q (w 0x23e0f5803e8107 0xfcc4c080690529 0x240e6825a80d3 0x5440ce8469132e) (w 0x16f40e981210f76 0x161c44986bf03ae 0x17242d0861507f6 0x1400180ef00d2))) (q (q (w 0x161f9879f0b86 0x167c36484210de5 0x6744c084d9132e 0x160c44d88950f76) (w 0xfcc12482d50c2a 0x1eec533875a8013 0x17244c0819d0352 0xfcc002806d0012)) (q (w 0xb9c16a85c30ede 0x1fbc1798787010e 0x132c17a84870f3e 0x29c07e844b10da) (w 0xd540628626800b 0x156431980cf0cda 0x265c36585a10b9e 0xcc1f989f3133e)))) (q (q (q (w 0x1234124889f0ede 0x16ec25d4009833a 0x265c449854f0d7e 0x217407783f30ece) (w 0x5540ce87950012 0x130c25c82770f76 0x112c4368005091a 0xb9c04380fd0f3e)) (q (w 0x1c16a80a705ea 0x3440180230fde 0x17543f48386800b 0x262fc80fd120a) (w 0x1c9c00485510695 0x224c174835300de 0x1eec029875a8013 0x1364246819d0352))) (q (q (w 0xfcc3f784cb13e6 0x2c01f40538f3e 0xe442d28b4f1136 0x1b24484894f13de) (w 0x2fc07580530d96 0x206442e8033113e 0xfa005c86d059a 0x1b400580538e9a)) (q (w 0x112c4368009059a 0x1c00680231006 0x1a0401f4005800a 0x174c56881d8800f) (w 0x14217882e8013 0x16dc152400b807e 0x8e09e8866801b 0x1f345b7813d0f6d)))))))) (q (q (q (q (q (q (q (w 0x101400d878b05de 0xf3c00540238046 0xcc2005c2ab036e 0x1a63c3822314c6) (w 0x20dc3d683f90e95 0x4540ce82de80df 0x3dc41987930626 0x1421783f10d5e)) (q (w 0x244457886c8123 0x1405a800b0bc2 0x22e4420409181fa 0x1424b84530f76) (w 0x1ff43d140a99116 0x21142f0888f0f7e 0x24400580050152 0x2a445780228153))) (q (q (w 0x8e02980050122 0x8c031800b0c3d 0x14c181845080a7 0x8e002842f0046) (w 0x1f3c451850d0f61 0x14e21786a1072e 0x14c031c3c510d9 0x2c2278005085e)) (q (w 0xaac0db880901fa 0x4140a6400b8046 0x1e7449080151232 0x340e488990146) (w 0xfc00582ab036e 0x1eec182879e8017 0xf12011c5cb1082 0x1432029c42f0d42)))) (q (q (q (w 0x20cc43880918a6a 0x28e029886d0f62 0x21c4054c53512b9 0x8444d40c590da) (w 0x227c05982e90a56 0x4422780c50d42 0xbcc16a80050c36 0xfc00580a701fa)) (q (w 0x14c3f782188043 0x1435082e705e6 0x246441f80a280a7 0x14029844f0faa) (w 0x29c07e82e705e6 0x2e01f80210016 0xfc00580110fd9 0x8654e87d48017))) (q (q (w 0x2a02029c919007d 0x22ba062c5eb07da 0xfcc36040cf8016 0x2ca06fc5cb092e) (w 0x1142059c01b113e 0x14217800b019e 0x10c415787f08017 0x253c4708a150efe)) (q (w 0x201c2b885290b96 0x220407e8529019f 0x3cc00286a11066 0x1fe401f40eb8016) (w 0x3ac1cb80f58c36 0x8ec00580f3085e 0x3d2075c005025a 0x3ac456812d0476))))) (q (q (q (q (w 0x12842538676823b 0x15c4420815f13de 0x1ecc07e8927080a 0x10bc00580f301d6) (w 0x14359811d000a 0x2ce2075c00b01e6 0x226c29082e902c2 0x2c07980ef0a6a)) (q (w 0x2cc01f40ef81d6 0x14da059c00501de 0xd24433803f00ce 0x2c5435980f5072e) (w 0x10bc29a82c301fa 0x20cc002886d0042 0x2cc3b280eb10d2 0xfa002c00b01e6))) (q (q (w 0x10144dc400b8f72 0xb842f5402185c2 0x2ce15d800480cf 0x1dda075c20b007d) (w 0x21d445640ef857a 0x32e06581ba81e7 0x3d629585351135 0x1d443ad86a10e9d)) (q (w 0x4762ea85e881fb 0x1162091c8251069 0x546265814d825a 0x54e2e181210379) (w 0xa0a0aac0050ed1 0xa441754161800a 0x3362e180cc82ef 0x2d20d9c5c10cb9)))) (q (q (q (w 0x186c3b540b593f6 0x6e62ea8722836f 0x18820dec5411279 0x441a241c98afa) (w 0x73e2ab8592839b 0x8aa0e9c09904cd 0x9e401f41d58682 0x76613d803e83af)) (q (w 0xfa0f5c201007d 0x19401f406b80d6 0x7a60f4803e80cb 0xfa0f6c1f7007d) (w 0x83401f41ef8412 0x7d626187d8807f 0x20520fbc83109f5 0x11d438541fb85c2))) (q (q (w 0x84410b41ff85ea 0x65c0c985b30b6a 0x170c2618149112a 0x288c50741498242) (w 0xfdc3ad42018eb6 0x15bc3c38b54840f 0x223450188ad091a 0xdbc3f7810b13fe)) (q (w 0x15cc43b410b919a 0x18c15e88a28413 0x186c4c3420b8c36 0xc344eb8770841b) (w 0x234c46683cb0af2 0x1c44387886114aa 0x1eb429a8b150956 0x187410682bd1086)))))) (q (q (q (q (q (w 0x8362ed881b0ede 0x7fe0ff88310811 0x94c275834303cd 0x6640868187027e) (w 0xdac15b81ff0f3e 0x10ec46e84190806 0x234c35b89d7130a 0xae40af867d0cb6)) (q (w 0x12ac39d87330e6a 0x22b42e58a390626 0x21f442088ab0f76 0x176c105820d113e) (w 0x4363b7861b0c3a 0x1e04455844f0145 0x43430d861d10fa 0x1d8c04887848147))) (q (q (w 0xaec11080050eea 0x139437384f88123 0x186c30e80908333 0x228a048c0a3021a) (w 0x28c048876d089e 0x113c41b4091821a 0x20cc097817d1692 0x210c54884ab0036)) (q (w 0x238415d842f0246 0x275c29a85c70e1e 0x48c42182570ee2 0x233447083cb0742) (w 0x171c388870f11a6 0xaec3b7842f0a6a 0x28e15d87ad0956 0x1b62086c11f0501)))) (q (q (q (w 0x7444ed414b8296 0x65a0bec6e709ca 0x96407541ff8422 0x14ac1d2420b91b2) (w 0x51c4798014841b 0x84e0c98197028a 0x85e44580b3106d 0x86621c83c7086d)) (q (w 0x2aa2115c065164d 0x17fc476890f04a2 0x8ee2e584e10eaa 0x3a126c4110eed) (w 0x20ca128c47708d6 0x9442f742579102 0x160c0eb822284a3 0x183c30883350bba))) (q (q (w 0x96e0e58a5c84b3 0x9b405583b10149 0x2ae2b78bbd1206 0x97e2b181cb09f1) (w 0x99e384866b0029 0x8e611c823f11b1 0x29605689fd0149 0x76446c803f047a)) (q (w 0x5443b641d98962 0x19452e4151906e 0x20cc00d8834847b 0x9d62b983d0847f) (w 0x14e2114c2290a8d 0x9e652e803f1062 0x108c16a80bf01a1 0x24241a683630c66))))) (q (q (q (q (w 0x9fe28e8b4e84f7 0xcca140c11f11ad 0x2d5a141c1d70fe6 0x1eb41f9878f033a) (w 0x44551833d106e 0x1415d85351086 0x8442da81528513 0xa642f34153912a)) (q (w 0xdc284859f0a3a 0x1a740218373071e 0x27cc45e82e50926 0x234c484883707e6) (w 0x1a54387894f0e22 0xde2e387190da2 0xda149c0d5075d 0xde41e80050ede))) (q (q (w 0x17e455281490f59 0xdc41d42a18f1e 0x14d400282930542 0x75c43d8548806f) (w 0x522150c32f04da 0x2cc01b4149863e 0x2ce0a880378512 0xbb2144c5f90c81)) (q (w 0xc7c19781d710f6 0xdc14480b28573 0x2fc12580e28513 0x6743b082f50556) (w 0x1de41f9883116ae 0x1b4417287111212 0x1ebc15e85c70e32 0x171c38b864b0906)))) (q (q (q (w 0x22161c12f01de 0x1d8412480d303c6 0xbd404381bb166e 0xc7c26182a105aa) (w 0x442e1876307e6 0x171c38888d30ede 0x1c5c3258483057a 0x4bc16180ef0b8e)) (q (w 0xdc14480b3103a 0x113454640098a6a 0xbd41418338806f 0x2b841c840b38c36) (w 0x694098827f0a3a 0x1d2c3c780d700be 0x1c44484871b0ca6 0x1db45a3870f129e))) (q (q (w 0xdc2d180b31076 0x113429a8011107a 0x113451840378c36 0x177402940d39102) (w 0xd92029c60f066a 0xb430581290a1e 0x16dc2de810514fa 0x170c15186d30556)) (q (w 0x1fcc30940ef8966 0x6ee16a82f30bce 0xa8c07785b7120d 0x2cfc3bc88310376) (w 0x171c38888d30ef6 0xdc06982bb0166 0x12cc29a861b089a 0x1ffa069c0090b86))))))) (q (q (q (q (w 0xaf406940ef8022 0x2b4a004c009006e 0x21ec3fa89a10ade 0xde197826d03ae) (w 0x207a069c00913f1 0x2406981bb800a 0x14d415d823e8013 0x2a0f1c00901a7)) (q (w 0xaf411f400b8c36 0x2429a801b0eea 0x172004c1e3000a 0xfcc1ba838f176a) (w 0x207a00dc8cd06de 0x260f180050012 0x26ba02ec29911bd 0x3a0f1c90911a6))) (q (q (w 0x18643c480cd023a 0x1a8401540cd8022 0x9fe05380cc8057 0xae2144c4b51451) (w 0x21ec54242a185ea 0x85c3bb42b9866e 0x1f3433c82fe8587 0x1eb40ce8944859b)) (q (w 0xcf455189550f1e 0x4433c884307e6 0x9b40ce8b5085bf 0xcc43c787ad0ade) (w 0x2a8c35d821f1486 0xb7c1f98619067a 0x2400885351086 0xa5c45f42df906e)))) (q (q (q (w 0xda14bc839059a 0x4430286070c6e 0xb3414186c2859b 0x240088583104e) (w 0x75c4d0843e8507 0x2cec03742cd865e 0x1b9c3f9831f03b2 0x209c166406f8012)) (q (w 0x170428b8515011e 0x1394373806f0506 0x544149878f052e 0xb7c00480110a6a) (w 0x11c4242406f906e 0x6e4478811d0972 0x18640d98011043e 0x228c15d806e823b))) (q (q (w 0x1134097406f8576 0xaaa037c06f0056 0x13ec01683b5172a 0x1394373883109f2) (w 0x6e644883e08367 0xb41da85e50555 0x1b9c41884f909f6 0x1422c402d89ca)) (w 0x36412841d980de 0x36625985c10c2e 0x12b403281270791 0x21f8702)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(2,1253428),(3,12752224401),(4,140203169316985),(5,140202833363101),(6,138001326964788),(7,14631420108),(8,163),(9,38386973864497126689980448),(10,9798992004),(13,37729248601662889456951356275126534067385367281689),(15,15385039450175134900229),(16,38388006850642804067246100),(17,5829873758661466062945),(19,66498447197157976588894352),(21,1013427578130604117),(22,127008962674740),(23,572010484829167671),(27,7464558150667166204303695495888993),(30,4612140928724499865629),(31,127555161342088),(33,983027153798351774229889196038),(37,1026890542418427989),(39,968361341327933576),(41,77380661402821425928568994),(43,1477237857079926791),(45,1720444882952609847),(46,1531271707766530101),(49,1144031967324651640),(50,9731907719),(51,1711436585125715997),(52,633902378359595159087924740258),(53,9731907717),(54,968358042658701432),(55,1148534461332889653),(56,519972560624343499849060016147181626384428),(57,229256563826773),(58,15385147562957692182545),(60,6383280592719455387664),(61,67707446749697457930748040),(65,1076457079710187656),(66,1720444884831559711),(67,103915527094324),(71,15503581351),(72,141302345416862),(74,62568921720526025079791752),(78,13909417045911195484207),(79,9076798001589943164999),(81,711638568233787445),(82,6494006101954683568264),(83,16980090932),(84,69827377963068),(85,7464518539004092550066910559789136),(86,932341889620869256),(88,76775866388575340004229286),(89,140202833322036),(90,549486988999696413),(92,1720444885033148487),(97,15089819494548301324294),(98,7708187196957802591970401326579741),(99,13208364209916567019527),(101,37783396443444093938540569),(102,9408979014756802945212),(103,38388007003775640114225207),(104,623989487468036877527014342796),(105,117661972242485),(107,702645110458204181),(108,9408979015306290323618),(111,572025878663061564),(113,86321663098932),(114,8117526762517597233299),(115,117107988783156),(117,127554490237064),(119,140202833797279),(121,76771217259555934519672864),(122,1884265),(123,139102516093015),(124,117108525670452),(125,117107988668468),(126,117661972430864),(127,38387195238936808475852831),(129,14647012062339038109700),(130,12013690932),(133,8377192291314056236651656125866009),(134,87421443301508),(137,4464580493530640916505),(140,139646433435701),(142,77078356093391329958748372),(145,139102583201846),(149,5172586445540940328912192267370548),(151,10201538613),(158,666601472448569396),(161,138554371514557),(164,9408875423714338119833),(165,7748474770410060284051),(166,15034122265),(168,123159530635318),(169,42374132407926213146952402488796561551),(170,140204711510040),(172,981886983952621719),(174,911157118285257446600089124880),(175,69825901346903),(176,69277554475032),(177,13023671549610718085140),(182,1044961022799544357),(184,959370085729984564),(187,139100771573907),(189,9076843046387410583591),(190,127008962683013),(193,702645112807268373),(197,10201530421),(204,129757876101284),(205,9408965504507206557855),(213,1035911485299957784),(214,32039855016569794759639046),(215,623991905946860888497117528197),(216,12987210473002788118559),(217,1135034115060039732),(218,76473782489599975722557588),(219,1148541610910539933),(220,138546787590196),(221,116556353404980),(222,38085258954455229361668140),(226,1315079681447600132),(227,1315106069726666756),(228,38387896246749454301323311),(229,15369347237),(230,70126147164364874680680500),(231,99143871261569238558097457),(232,15369281669),(233,628943061382923777836328411271),(234,7748194937404919201580806190850092),(235,1450157),(236,1148541064509857877),(237,1026915284114505781),(240,33249297399070480161701920),(241,1878069769794977812),(242,32038674285319895036256262),(243,32040297616812779986280454),(244,11745419399),(245,15637815461),(246,11208532105),(247,127555161342116),(248,13208620927739778359383),(249,126456656355462),(250,9408807868623033196694),(251,1044961022799544372),(252,8191345248066774179987),(253,37782916796570230849773585),(254,990861195576000564),(255,8486502182437828944022),(256,12101712696677484773401),(257,53500944979185885357678734),(258,454916894987296850),(259,9664659537),(260,1657384043480408143),(261,1044961568394117254),(262,4686036001305194381350),(263,11611185204),(264,15436669071),(265,549702807765550168858441203844),(266,193520556793943),(267,15033639008),(268,1540278906820091926),(269,636364051308904352437985411124),(270,67706339868491292473434247),(271,1040449722094067847),(272,1135024762164027444),(273,102266259734690),(275,860291443549528221),(276,1657381842846195757),(277,792720955323547783),(279,1657381842846064677),(280,114852638899369085350821916),(281,1130524467044843668),(282,9408970012502665863330),(283,38388006954236044078727216),(284,130307698565256),(285,34897343597550057887119129673395410492580658888748),(286,792724804889354375),(287,963886876610854966),(288,33249445004549917436936224),(289,16980385844),(290,1067474069576982676),(293,12544394014352011280404),(294,123155503849568),(298,67101913865684573723173006),(299,139103322144852),(300,633902378211953671195804008610),(301,1031421083302281352),(302,12752224305),(303,1139538264443338925),(304,74357461319992923332534415),(306,59152755433121046056936128967443071012),(307,10268852361),(313,1841999188716781584),(314,15237474527328124657678),(315,1148540514956050552),(316,1035924682459643956),(317,1032518163355739087359190212693),(318,37782510914157413711216669),(319,9408979014756802945076),(320,8818259823696691724431),(323,1148538315798208669),(324,47153715423753819292180504),(326,12550823988),(327,115465993148859566279753775),(329,4612231011162609066013),(330,711634718332035101),(335,14094852773211485429791),(336,1148506976092921908),(337,103366039732276),(338,103366039601204),(339,97867541938228),(340,1540284404982276118),(341,103365100077108),(345,1540298698364862486),(346,6493825939826035982430),(348,140750240366749),(353,15033171992),(354,1540281106178498585),(356,138552828133500),(359,1108009767241474203),(360,86869472370711),(370,193520556695583),(372,15301804137),(376,76473265944715673285705885),(377,12684992564),(378,12684861492),(379,1148557008502423604),(384,7010514936568910889104),(385,139102516387892),(386,4686022487206770499613),(387,9298010295745312423989),(394,314468810017930061362114166815),(395,139103321735325),(400,1148522919883980959),(413,463918596079878212),(415,881516675039932465394288345092),(420,207266465685605),(428,812186593374775213263990423622),(430,7647099845563655673508011121967152),(431,563005484463005721),(433,14228693133),(442,15237479035876695269455),(443,59489890207579535826670932935758250000),(444,812187197062890234389511913540),(447,609136323133350497794323972231),(449,117661570228367),(450,126457663250566),(454,463924094242054226),(456,12544263398417475207174),(457,15053020595190753755202),(461,8191210156572640796814),(462,4612068857384620294164),(467,1031444175731146949),(469,117661972529180),(470,436896997912608790),(475,124832438029156795909070902),(478,16913375373),(481,115464517409335318783057928),(485,227057674674255),(490,68726456885333),(492,628941247698974383220349649038),(496,138546787024920),(498,8191291231262276173935),(500,1585320401457242144),(504,1139533865389334624),(508,193520556302353),(509,68726255427666),(510,1878069771070382148),(511,15034097808),(512,1071984270166769830),(516,117108995498036),(520,123153423269913),(522,1139531116677685405),(524,1540282755446136839),(531,4612122919274396909628),(536,108202919607636519708975187),(537,235853767778391),(545,4685959440113609506864),(557,462801633230767016998571444031535125348372),(558,77380661434359820144066734),(559,34897321348528111394905332454234348476499594002478),(560,37782732347132897147518996),(566,139103053717710),(567,121510330744989),(569,76473782476075430529114247),(572,69827377799253),(573,2150183033198864486649485104529412),(574,117655865049141),(580,1135030266232430748),(581,1540287703248683030),(598,15503515783),(599,2150173131189928875084353894891550),(600,10268844169),(611,42207532655818064223487422192606650504),(612,959348643239198744),(625,716156463525953656),(629,37782953658532082238308398),(632,881489780646695517812570234948),(643,17046683673),(652,15385147564608570490916),(654,544992736160948244),(658,1711436585125765149),(659,463926292660912148),(669,8707899156614453166213),(670,77078245480468785201930390),(671,6936846556150166541254919729627140),(674,3657466509564609364549745593785629328673931268),(677,8117490733721517793428),(678,4686036011203483730014),(681,32946955232168386186657838),(686,114861087508177387602190381),(690,8449626711987856973876),(693,257512685553906575993640984584),(694,138554371571884),(701,14093884496543895789647),(703,13503584176538181550126),(708,123323420585954959998599200),(709,5172623584951930275257692554887330),(721,1153061703212212276),(724,563005485268369440),(735,9408947487359112798260),(745,208915598254109),(747,3023129),(748,140748361293876),(754,130305819648052),(759,77380661434359819607441570),(761,80274080735352),(763,1153060607593250978),(774,9445881522749001294014),(776,1153061708313116862),(785,1148536113151058067),(786,1022563257273840241868556894227),(788,9408839379524156366998),(789,1823994134176776196),(790,1842008532686258180),(791,1148555360443572383),(792,1751958533056086060),(794,68726389776469),(796,1878069770868924468),(797,3547445),(798,463918596079403028),(801,4686036001307275018300),(802,7859209280796557885492),(803,193520556253201),(804,3252501),(805,3481969),(809,3547417),(810,61147003097275227364555517762478899266),(811,15237582622516415488022),(812,3547421),(813,3547423),(816,88558502237201202464522306),(817,3350821),(819,14093884489945752133694),(820,14942340130748496445506),(821,10268778629),(823,1819512527466643500),(824,69825901371479),(825,14057162137485802512482),(826,13577290084189959757871),(828,125350030385206),(829,21104030004188964360348868416266231852),(830,3547447),(831,648584323548848157),(833,14352026303792258015238),(834,7464189208867978022722121358434310),(835,3252549),(836,3252551),(837,74357461301979076927676551),(840,3449161),(841,3481929),(842,3514697),(844,15385147559110341443610),(845,66527433596960),(846,14610298737421724516418),(847,115465993148849670004015151),(848,8120885333),(849,226507918942295),(850,1896082519909613618),(860,1945623764205535252),(861,1148557008569884834),(865,1153061704151875741),(866,544992736026271761),(867,13134969058334249623588),(872,3514721),(873,124807187562548),(875,124805576818740),(877,8449599695888791535749),(879,9113547359708362563741),(880,3449189),(881,3481957),(883,15638257893),(884,4686036001307274739750),(885,3449191),(888,38387896242242555669512224),(890,126037453139026698543071284),(894,1477237308465479748),(895,27918278760),(896,1148531716178305178),(898,188574767784023),(900,10268778631),(901,68916889244808477129547828),(902,1000370404307623117354906796076),(905,117658348609669),(906,544992186069606422),(910,32040334631918460121686022),(911,119860593524856),(914,4686036000206823546911),(919,15237582613719651172374),(920,71335183677961896652873934),(924,140204712886324),(927,9408965512752537133215),(928,1022438075987951764),(929,76170886956420412948971652),(930,1153010575720194100),(931,1585320401456832529),(932,66498779337639290651852852),(942,194072191590460),(947,563005485268844629),(951,67),(959,1720444885033345086),(966,1139548159779504180),(968,262470492037476332793191841836),(973,8117526774612090732596),(974,105014904504479),(976,77077544251975361669415054),(978,999903581552402574),(979,12987079838375883300889),(981,135802303709236),(983,563016480653484084),(985,139102583947384),(990,193520556285977),(992,1612358492500041798),(993,56825564738566216843952152),(994,1153018272503029917),(995,135802303840308),(996,959350843269759096),(998,125352446599222),(1000,66527701630993),(1001,3579051200253008257049),(1003,38386973864499874327928857),(1006,117106042126360),(1007,707149264137011320),(1008,193522570109007),(1009,544988887534264349),(1010,633902378396380561943999946914),(1011,7221384602531700378310817012285462),(1012,140204712763444),(1013,1031427678694064180),(1016,544992185599803414),(1017,17114325164),(1018,1657385142991986736),(1019,7261734061884462672133291944763462),(1021,8191210155471250104462),(1025,117658012532788),(1026,14093884498193632993367),(1029,140204712886429),(1031,125352446558233),(1033,117110606028852),(1035,137999716352052),(1037,117655865049113),(1040,116556353404953),(1041,8458074321772939509301886037884957),(1043,103915527094429),(1044,8707894630471481794700),(1045,38387453493361538668879903),(1046,37782510914157413711192081),(1048,15369281588),(1055,1153018273174143135),(1059,14647106643980540108804),(1060,1148548762098712766),(1061,959364588171845684),(1062,9445881514501254660255),(1063,15385147566807795408932),(1064,15237762766501980201061),(1065,12618536782715201241110),(1066,139100905914530),(1067,1477237858892283912),(1068,262470492037476332790507159556),(1070,80273342496888),(1071,3837359660480470450184),(1072,15237582622516214161430),(1073,1450129),(1077,519972560299795228375286837202176205438980),(1084,841875699574179399193472434182),(1085,1450159),(1088,16980385847),(1096,138546787590169),(1102,11074052148),(1104,208915598630972),(1105,117661972242486),(1106,74357129229057799958372487),(1107,139103322161238),(1108,38387896273773801046147134),(1112,1540287703718486098),(1113,126451958226998),(1114,1878091761571389541),(1115,1720444885033271358),(1117,1540282755446382614),(1118,1711554783766814797),(1121,1720444882952806462),(1122,3416421),(1123,33249445004552116728627268),(1124,108313439240333),(1126,3383639),(1127,2810185),(1128,4686035998007330529311),(1129,3416445),(1130,3121505),(1131,131401304367238),(1132,127555161325704),(1133,990895282651873413),(1134,1540282755446104086),(1135,186922815889428),(1136,3383679),(1139,124807187431476),(1140,12617964806318856790047),(1144,1148557008704340130),(1147,1148505326489878670),(1148,1540298698834763798),(1150,29319919505397767626555414),(1151,3137889),(1154,141295700902008),(1156,3416405),(1157,4058770141607484588068),(1162,1720444885033402430),(1163,1153061709319864508),(1168,846773498512949407),(1172,74357498236005668642668679),(1175,140754602557599),(1177,1148541610709139598),(1179,119687567288493311217205314),(1180,9445881522749001416894),(1183,8117414155484079988869),(1185,1026904286045216792),(1186,3579051200253008281620),(1187,3514709),(1191,3383655),(1192,1720444883154198590),(1194,702608274738290709),(1197,115465033918152339079282710),(1198,572025880273813564),(1199,140204712829085),(1200,70126220933327874010955926),(1202,9076843046387410083975),(1205,3837359660480604667912),(1206,31435650401713008331194376),(1209,1477237858892300356),(1213,9335083949870810767524),(1217,11990861078954968186946),(1223,1540282755446136851),(1225,1531270608053510173),(1228,125352715067446),(1230,23623114784),(1232,1148555905367113890),(1233,1139532216055480440),(1235,186923755413524),(1238,14905446626656480772125),(1242,959353042561581192),(1247,3984965147614192730144),(1248,1477236208819634246),(1250,32644834507279763107266628),(1251,257515709270439689015296950280),(1253,9335097462319832473764),(1254,25692699076967891776733192),(1256,9408947493956786569375),(1259,1540300897656692758),(1262,9260828528287299371040),(1263,117108256800821),(1265,63475173286816934754680979),(1266,9408947493956987871391),(1267,3800466180030907809814),(1269,8265069183311872639112),(1272,208915598884965),(1273,23623114846),(1276,116556353404981),(1281,124825649627337670324174870),(1282,83571004317720),(1284,1531271707766267929),(1288,1540278906819895303),(1291,1031448570488528965),(1293,1535784652907249672),(1297,79172890468361),(1298,711652309847171095),(1302,193520556818509),(1303,4685936913318104317974),(1306,138548666663033),(1308,14093884498192089145375),(1314,8781505959233355767953),(1321,75564874335441879278280861),(1322,4686036011203080994878),(1326,96768164659336),(1327,1477237856945709064),(1330,13208364209916567281702),(1333,13208364209916567396390),(1334,1720444883154100286),(1336,139102583947318),(1337,9076870068535266394247),(1338,126457663250599),(1343,83572548050968),(1345,123153423269941),(1347,127008827703396),(1349,1130533264211607716),(1354,6420241645857945133211),(1355,1139540462862303411),(1359,4686035998008270110752),(1360,1585336894333083680),(1361,140204712845471),(1362,105011816611870),(1366,3579091735399239286804),(1369,77380661434341676591579256),(1370,1004420928095117432),(1374,1148557009710989502),(1375,1720444884026351671),(1376,193520556679200),(1378,4686036001307274756156),(1379,940937197001182941846287638613),(1380,1711437685778587708),(1382,4990022472863264961729953019347078),(1383,208915598377019),(1385,9408965508355497582782),(1391,208915598286893),(1393,13208337187768912715823),(1396,14093884498193162887207),(1397,990910129817288852),(1398,1004420922859765790),(1400,990910129816895557),(1407,1139532215585316984),(1408,193522570109015),(1410,15385147564608570400813),(1411,13577375652582880043056),(1413,122408425186410819356295234),(1414,119688342092277903713206338),(1415,13577366645385034596400),(1418,3080313),(1428,1477237856945774609),(1431,130307430326404),(1432,14610393324560650289196),(1434,1720444885033345118),(1440,1657385142991847469),(1444,66526963810336),(1445,207266331443277),(1446,3800466176178926116886),(1447,196819494387791),(1448,4058752123909030936608),(1451,544992736026689568),(1453,193520556285969),(1454,9335178527112722612397),(1456,1477237857079992337),(1457,4685936913318305644566),(1459,436899197472735254),(1462,1585320401456848913),(1468,2924853),(1474,74357129229057803783684231),(1476,14363033697),(1482,138554371571901),(1483,38387453493361538668937248),(1487,25233924197),(1492,139654017433777),(1494,9408911461862038323398),(1498,208915598884941),(1501,1711437685778194461),(1502,16040902799),(1506,13134550210374361849892),(1510,1585336894333050960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720464 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x582128c6390e21 0xd7c41c42839122 0x1de214bc76d0f1e 0xa5c15e85c704a2) (w 0x36401685350506 0x76400280b30056 0x2400885f900de 0x15a015c9f90013)) (q (w 0x1f9412c405786e2 0x12dc18f862f125e 0x2912037c61b0b82 0x2ce2c1808f0646) (w 0x2601580090375 0xae4698909158d 0x36617a80e30fd5 0x4840cb85c302a5))) (q (q (w 0x54e002877881c7 0x2e120ddc2d9159d 0x1ac00a41d9824e 0x134223406580ca) (w 0x4ba12cca7504a3 0x162a097c0090896 0x440eb887b0fe6 0x29d402282788507)) (q (w 0x10413c4297870a 0x96614b844704b2 0x6fc418851902a5 0x41440982a705aa) (w 0xc7c0558614859b 0x1d84362873d00d6 0x4a444e82a1102e 0x96426482cd002a)))) (q (q (q (w 0x170c1418297088e 0x58429a8009081e 0x1ddc1f9877b0bf2 0xf92035c011000a) (w 0x9b443187f507fe 0x134023804104f2 0x103c2e1837d088e 0x54a026c5350012)) (q (w 0x102424486db027a 0x13241668015113a 0x243bb806b009a 0x1c5c325871102aa) (w 0x4bc0b080050b8e 0x2422485350bf2 0x27aa055c2bf00d7 0xbda023c0470082))) (q (q (w 0x7f413f81558852 0xaf400485f91086 0x17ba0fec0ab00d6 0x170c13f861902aa) (w 0x6845ab41558022 0x9e629a83f300d6 0x6fc41885190f6d 0x41440982a705aa)) (q (w 0x96456640e781ce 0x103c2e18283052e 0x1fcc569427f8012 0x205c1ed82f3054f) (w 0x3ec44e84470556 0x9fc02680150252 0x103c2e1827901ce 0x1124035812d0a6a))))) (q (q (q (q (w 0x192c38880090156 0x10440fe8b150e2e 0x39e004844900d6 0x153c012853b0a71) (w 0x98c2cb8a5d03de 0x1b5c04386150ade 0x3ec44e82ab102e 0x9642238125002a)) (q (w 0x103c2e18283052e 0x4418f80090a6a 0x19145788972804b 0x21a094c01106d2) (w 0x22743a488170e7e 0x111c092801501f6 0x9402684890252 0x14d420785c307e6))) (q (q (w 0xa8400481550892 0x1c6434a80ab01ce 0x4458a87170c96 0x24224806b0822) (w 0x9b402a8a5c804b 0x2bac3638152809b 0x3e423781bf1062 0x21c01b406b8812)) (q (w 0x6743b1831f0166 0xfcc3b0828909b2 0x1c5c32587190da2 0x9409780050b8e) (w 0x1fcc30a40ab8022 0x1ac107800d0b02 0x2ac20482f501f2 0x1ddc2e38711118a)))) (q (q (q (w 0x170c2fc800502c2 0x2ae0978009004a 0x239c25683810255 0x11bc3cd820f054a) (w 0x103c20482f501f2 0x160415340e78022 0x3e4073820f001a 0x94004840905ea)) (q (w 0x44c3c7400d825e 0x104400683f3057a 0x12b4494400d8156 0x112429a800c804b) (w 0x1a241bc400d8012 0x39e07880148157 0x3a089c3a715d5 0x3425f84b90fd2))) (q (q (w 0x1d82092c12f0372 0x1c440ce88c500d6 0x1d8c29a8b151692 0x112c09284c3091a) (w 0x24097800d097e 0x342468b4880d7 0x2bb2092c06b0342 0x17e40358125057a)) (q (w 0x112c126406b801a 0x1ac00684b30012 0x91a035c119001b 0xbf449080810ace) (w 0xcc00a40818022 0x2fc06e80e90722 0x5d40a2826681bb 0x9742cd4119809e)))))) (q (q (q (q (q (w 0x2f42d88446824b 0xe3c20b814506d2 0x13c090805504ce 0x1234266849f0f5a) (w 0x242441e80dd13e6 0x1b443f086950e22 0xaec03585c70e32 0x492035ca050d36)) (q (w 0x1a7a06ec3090bf6 0x1c5c325870f11c2 0x27e415f806a824b 0x4a6006884480d7) (w 0xa7427286e702d9 0xa3c2b889ad1076 0xd3c33c8b0b0caa 0x269c2d385a1069a))) (q (q (w 0x255414989930846 0x1c6c31d876f0f1e 0x1c3c47087111212 0x126c2e387170c96) (w 0x4a441e84cd0922 0x1b444f9869b00d6 0x27e415d85c70e32 0x51c180406b8a6a)) (q (w 0x218c43d80b10446 0xbf412f89210f3a 0x4a058c01109ca 0x15c445440138936) (w 0xe3c02f815c8257 0x5565de8610825f 0x79a0b0c5d70b2d 0x1714345416d84a6)))) (q (q (q (w 0x79e44088408373 0x4b421787dd10d9 0x171409080b083df 0xcac10940b18dce) (w 0x74c007808103ae 0x3e00884150242 0x2040eb887b05e1 0x8aa040c0110ac2)) (q (w 0xffc0c8825502ce 0x2ad438f800f07ae 0xbf42fb880b0102 0x1f7c07484150242) (w 0xc64199400f8022 0x1b0c2ea81d700d2 0xbf445689050b86 0x52034c0111156))) (q (q (w 0x2a54013408182ee 0x4411140278022 0x7f6008879c82ef 0x2682111c0110f89) (w 0x44043422b8022 0x91e0088826810f 0x2152129c011107d 0x4417842558022)) (q (w 0x976008892084b3 0x23c213cc0110d75 0x4418b427f8022 0x6de00881b68507) (w 0xc82149c0110bb1 0x4410142a78022 0x8d600882348407 0x89a10dc0110435))))) (q (q (q (q (w 0x443a242278022 0xb7e00885a2859b 0x2a109c0110425 0x44150400b8022) (w 0xae600882b88543 0x14a01bc011006d 0x4436140538022 0x46008806e85cf)) (q (w 0x71a037c1ef0315 0x59411681d50cc2 0x1c20b2c285053a 0xb7416b81d50936) (w 0x107c2d0840702ca 0x18ec32c890911c2 0xd3c36a86cb0d92 0xfcc4a284d906aa))) (q (q (w 0x1b9c0f9407181aa 0x72c52e88d902cb 0x27aa0e3c32f04ba 0x95418d8093012a) (w 0x218c090821d038e 0x6743ad87bb0962 0x227c42080710352 0x222c3cf818b10b6)) (q (w 0x21ec19b407189d2 0x170c13c811d08ba 0x177c03888ad120a 0x1a0a038c06f0836) (w 0x18429c863f0a02 0x1540df81c311b2 0xa3c2a940398072 0xa74279859f05ae)))) (q (q (q (w 0x1d6c4318039178a 0x133c5ad87e10922 0x62c096885b085e 0x2384358863b050a) (w 0x1b2c32586e30d4e 0x215c1f989c11212 0x3544d386ad0d26 0xe6449835305d2)) (q (w 0x1fcc0eb82fb0671 0x674268848d157a 0x24142e18aa30f76 0x24243658039115a) (w 0x21040388893134e 0xfcc3cf806f01aa 0x1f7201cc5df1116 0x1860c5812d085e))) (q (q (w 0x187c4498165066d 0x297446c85f908f2 0x354170839d037e 0x1d6c431818b0962) (w 0x222c45583f3105a 0xb1c4e8815680df 0x64c1978511016e 0x22b42e1831f01c6)) (q (w 0x874090848d00de 0x27cc46c8a5d009e 0x6fc25888630f76 0xe743ad819d0d96) (w 0x354416827d03c6 0xfcc0c5806110da 0xe4455879f05c2 0x11340c540399116))))))) (q (q (q (q (q (q (w 0x8440c840398072 0x48420b8145088e 0x80c0b380ac80c3 0x74c04c83ff0322) (w 0x99c027806f8fbe 0x48401c84c100c2 0x21ec12e40618316 0x3c2b081cb04b2)) (q (w 0x62c57f871f0232 0x3e01c841505fa 0x48402789e304cd 0x1ba038c5b10b5e) (w 0x13040308071026e 0x1860c581210072 0x6fc353885101d5 0x2fc09b8527134e))) (q (q (w 0x3c08c88930a72 0x15c4295806115fe 0x112c436889b115a 0x3e01c82fd0316) (w 0xcca030c49f1055 0x21ec0eb824703fa 0x1c630f806f8446 0xfcc03087bb001e)) (q (w 0x226c45685711116 0x1f7a007c8410072 0x25644f80bf0496 0x154133809f071d) (w 0xf0425f80950272 0x112c43685c30072 0x1a4436589090316 0x22c13a40998d9a)))) (q (q (q (w 0x2282045c3f3093a 0xdcc0d683910532 0x99c52f838f015e 0x22c04a813900aa) (w 0x1b3448488d30d22 0x227c1fc86cb0d92 0x1fda045c3f30a56 0x140c0e585e30fe6)) (q (w 0x77c0ae8a5d09d6 0x1cac15b81bb03ba 0x251c33e894f0c96 0x25435886a70d5a) (w 0xb94246849302fe 0x227c42d89f309b2 0x224c14283f30a56 0x12c409c88630c6a))) (q (q (w 0x9d204fc08b0eb6 0x1ec04a8089093a 0x1b2c36480991212 0x222c1f9852b0072) (w 0x12c409c844b10da 0x60404f407b8316 0x218c03d89f309b2 0x170c1f9808b0eb6)) (q (w 0x21042fc80691116 0x62c225886d0072 0xcb4041824680f7 0x1fcc30780370c2a) (w 0xc41de807d1516 0x1b2c367827b0c96 0xde0e885df0b86 0x218c03b80a514b9))))) (q (q (q (q (w 0x74401b83f90eb6 0x4cc09a806d0882 0x21b431a889300f6 0x1a43dd852b0896) (w 0x222c0c585f90072 0x226c01c818b0292 0x3e0c5844d001e 0x13c3ef84ad06fd)) (q (w 0x111c2dc841704ce 0xe455a871f06f6 0xde0c5800f0b8a 0x126c58686930155) (w 0x2fc4d38aad0d5a 0xdc1d484810232 0x2c444982e906a6 0x216c21782fd082a))) (q (q (w 0xfcc0078501113e 0x62c225886d0072 0xe44458071115a 0x13ec0f68516806f) (w 0x224c1a684e50dce 0x230c09c8205083a 0x15dc48488e1012a 0x18436586c90ade)) (q (w 0x127c42084cf0626 0x3c2e280370f76 0x112c436803907e6 0xde44588ad0316) (w 0x7741028a870a3d 0x19f447082b71186 0x133c2b786d50d92 0x127c142831300c2)))) (q (q (q (w 0x48422287bb1082 0x171445680370202 0x21b444583f3001e 0xcba01bc18b0896) (w 0x5a4030c21303ae 0x64c133804f01d2 0xe4261831f0c46 0xfec449404f8316)) (q (w 0x111c4b084030dce 0x1c625683810b8a 0x224c27286e70a35 0x12b4038848d0ece) (w 0x13fa038c5c50702 0x23c0f68177048a 0x152c0bb40778dce 0x1dc28b8583048e))) (q (q (w 0x5da03bc6e709ca 0x7b40e585170b06 0x1d0c03b83b909fe 0x9ec44984e50dce) (w 0x1d6c1fc86cb00e6 0x19ac25884170296 0x1c43ef813904ce 0x3c2e2804f0f76)) (q (w 0x1a42ef844b10da 0x62c01c80370bf2 0x91c068404f9116 0x2eb40d7858306c6) (w 0x1c627286e703a2 0x1c444982e907a9 0x4cc09a806d088a 0x17e403485df009e)))))) (q (q (q (q (q (w 0x62c225886d006e 0x62c226800f0072 0xde0ee804c801f 0xdcc0838059138d) (w 0x13650d84228073 0x4c2027c563054d 0x1663ad8a23034a 0x982034c247065d)) (q (w 0x954199406d8b76 0x1864497831f10f6 0x12b4040817680e3 0x139420089cb011e) (w 0xcfa03bc6e702fa 0x6fc03b88930386 0x3c3d9887d113e 0x138c0f6813880f7))) (q (q (w 0x1b9c0be80770802 0x224c174826480ef 0xa7405f80770103 0xc2c14f87bb00f6) (w 0x15bc2bc88410b4a 0x23744eb843712b6 0x231446688e110c2 0x1b5436586c90c76)) (q (w 0x226c47e84d706d2 0x216c4568671092e 0xeb41f987b30316 0x1a12041c00f10fa) (w 0xadc1748225027e 0xc2413c87f3030a 0x268c42088dd0c1a 0x19f432d88cd0c96)))) (q (q (q (w 0x1b24367827f0b82 0x135c44d83710daa 0x1eec24c8b4d11fa 0x257c30c80710f3e) (w 0x22ac3d9889f0106 0x20e1f9800f10fa 0x126445680710f75 0xa543cf4089892e)) (q (w 0x52045c95f00e2 0x1dc20080e1095a 0x1a8a03bc17d0dce 0x1ecc03b856f0cae) (w 0x19c444d818b1156 0x14fa04ac00f10fa 0x99204cc1c10386 0x169404c829d16f2))) (q (q (w 0x275c21b805b0af2 0xa1446688e110c2 0x25444982e90d46 0x22b4044889f10b6) (w 0xda445587b30116 0x256007887d06d6 0x63c0d481450f3d 0x1c2425888d70eb6)) (q (w 0x97c09c81fd04ce 0x5f4272807709c6 0x3c3d9818b0dce 0x99421986e48133) (w 0x10dc02d85790b4a 0x2334470886113ae 0x224c17486a310b6 0x25405f829b0132))))) (q (q (q (q (w 0x226c044836906d6 0x1ecc04588ad0ce2 0x256007887d1156 0x2661ec83dd0705) (w 0x22404a87050875 0x20c04588ad10fa 0x2104455800f0f66 0x21741cf8046812b)) (q (w 0x4e416580bb02b2 0x12c449f8863000e 0x3b417e847f02ea 0x6740d1879f0eb6) (w 0x132c0c580950f76 0x20c00788ab0f66 0x2eec46a89f2808f 0x25646887ba8107))) (q (q (w 0x27e00780df10f9 0x2ef40eb839b060d 0x1844497806f0666 0x118c0ca40a5863e) (w 0x12241dd8bbd0e3e 0xef429d87411092 0x2ae0e883610062 0x1384105867300cd)) (q (w 0x2ac44985390aa2 0x132c0c5800301e2 0x1e7c07a889b0bbe 0x6a40b18b5a8157) (w 0x4ec00a808d0eb6 0x64c0cb80bf01c2 0x1e7c05584e30272 0xb4c0bb408d8316)))) (q (q (q (w 0x1d0439f816f02d6 0x14ec38f85ad0b76 0xef403e807f1516 0xa1c0e883610062) (w 0x122c20680da8063 0x118449b86b50c92 0x27140df83510a32 0x14e42a884e10416)) (q (w 0x47c00b80311126 0x56c076813909c6 0x4b444f885b011a 0x12341f985df0316) (w 0x3d420d84990f76 0x3c43e889b06de 0x15d4062879e8063 0x234c50186cf028a))) (q (q (w 0x1a3c34686930326 0x154133838f0236 0xdbc1f9818b10b6 0x3d4018800f10fa) (w 0x12643dd848d1136 0x9ca018c00f10fa 0x15fc0bb86f7044a 0x2c3c2b7824f13ca)) (q (w 0x1ca4059864b0b2e 0x15440fd80670eb6 0x12341f9889305d2 0x21f424c87bb092a) (w 0x22b42e08501001e 0x13ec0e5817680fb 0x109421582cf04c2 0x138c09c8193032e)))))))) (q (q (q (q (q (q (q (w 0x2ae373817d09ca 0x2b643d808f0f41 0x1a4057c1d702ed 0xc7c0c48147015a) (w 0x66c2d98260815b 0x27940bb40b18b82 0x1a400381d711ae 0x2b40ca80b1048e)) (q (w 0x1e7c0768139023e 0x62c24680ab00fa 0x21f424c87bb063e 0x1a645685c1001e) (w 0x1e7c30a81a913b9 0x64c0cb814511ae 0x1c24258811b0eb6 0x1a403ec18b04ce))) (q (q (w 0x12341f980310b82 0x21f424c87bb063e 0x11c04f88ad001e 0xc40078b888063) (w 0xd642b989828063 0x179a04fc59d0b36 0x1b2446988cd11f2 0x1c7a055c9f30d96)) (q (w 0x5cc123807f0e02 0x2b605684e311b6 0x91c47b806d0179 0x99c20980e5028a) (w 0x3c14380ad0272 0x1b60c580ed0b82 0x297401f86e703b5 0x1c12382f9011e)))) (q (q (q (w 0xc4055403f90c6 0xc6007887d008e 0x10b40b982f91191 0x11e0a2841301ca) (w 0x2ae09c80ed08a1 0x2b6455807105a1 0xccc19b887b04a9 0x63c2328730816f)) (q (w 0x17b41348585032e 0x65a05dc4e504aa 0xcbc5d483e307be 0x26403b80b70176) (w 0x1394373825f03fa 0x12c426340998f66 0x15141c484ec816f 0x16c21a859f0aa6))) (q (q (w 0x1a44461860112a2 0x7c46688e10796 0x1b2436682af118a 0x2dc3ad87470d96) (w 0x216c19782550492 0x2242658101113e 0xfcc05688ad1156 0x21f408a87bb0222)) (q (w 0x19ba05bc18b001e 0x15e4315859d0aaa 0x1b3c0f0801f0c96 0x1d1c0d482c10d96) (w 0x21ec0eb875b02ee 0x227c42d826d10c6 0x1f2409c40bb87e6 0x21aa05ec4b1043a))))) (q (q (q (q (w 0x2e5c00f88e10af2 0x1d1c0d486cb0d92 0x7f411280bd0eb6 0x1e7c05d80b70612) (w 0x2243d9889f10b6 0x224c08b811107e6 0x4543dd809905d2 0x2b445686711136)) (q (w 0x132c08088ab10fa 0x4e205bc00f0316 0x3b407280d184ce 0x1eec05b82fd08fe) (w 0x4040c5887d022a 0x210400788ab0f66 0x1bc3cf40b78062 0x22b430f84970106))) (q (q (w 0x3c43e85df0996 0x36e0d6833a8107 0x154258867f12d5 0x1e7c06d886d011a) (w 0xc7c1f9818b113e 0x226c1b780f50106 0x21f424a848f091a 0x99c4da408d801e)) (q (w 0x64c046814508a2 0x20c18f818b091a 0xe32046c4cb001e 0x2341f984cf0eba) (w 0x236007887d1136 0x123403e806908a1 0x170418f85f907e6 0x132c00780b70106)))) (q (q (q (w 0x12f40a7819280d3 0x21b400b8731002a 0x146c0218847095a 0xdac27286e70d3a) (w 0x14f421a889306d2 0x16842a785510aae 0x23342f385eb0b92 0x1b2c364890911a6)) (q (w 0x17040348427099e 0xfcc041831f011a 0x40405b889f10b6 0x21f401881170222) (w 0x21f41688841001e 0x84a00bc031001e 0x8cc0da403183fa 0xa60bc817d0052))) (q (q (w 0x3b407284e301a1 0x1dc04040438316 0x15bc2d2836900f6 0xaa421b843b0622) (w 0x62c42d872f0cae 0x19c444d802f10da 0x1eec24b805b0796 0x3c43e88e1053e)) (q (w 0x211c5984069919a 0x1d6c184801f0c06 0x1e7c05d80bd065e 0x21b416a889f10b6) (w 0x16c20c898f005e 0xba41148893092e 0x231403481010132 0x238414f87bb0d96)))))) (q (q (q (q (q (w 0x19c444d86c9119a 0x5c1f9818b0996 0x22b458086cf0c96 0x10a00fc00f10fa) (w 0x7c23f80ed0052 0x2334470829f0f76 0xb540c58b010d92 0x226c017886d002e)) (q (w 0x22b4007887d0ce2 0x22ac0418094803f 0x210445683f3003e 0xadc0b68186803f) (w 0x19f432d860d0612 0xdc444d86d50b82 0x1eec47e89e709aa 0x1c4056808b0112))) (q (q (w 0xfcc4558841113e 0x1e7c16e82d710fa 0x2acc420828512be 0x5c16a85f9120a) (w 0x7c455800f0f66 0x185414087fa8053 0x11bc036402f8c52 0x22ec429886d1136)) (q (w 0x2aa021c00f10fa 0x1b2446680430202 0xbc24684c513e6 0x294c36f829104ce) (w 0x21ec0eb822b02ee 0xb5418f832f000e 0xb843cf801f0996 0x62c00780170052)))) (q (q (q (w 0x13940bd82b6805f 0x224c021c30f0dce 0x17042f189f109d6 0x226c2d0836906d6) (w 0x214c15484370876 0x1b2433e88d3119a 0x4544f986d50d96 0x7c42d8841050a)) (q (w 0x126400b802905b2 0x3c43e802f0f76 0x7e07080e6802f 0x5c014c44f1115) (w 0x8443e402f8316 0x79c45580d5001e 0x292010c0171116 0x4630d8011096e))) (q (q (w 0x226c27585c10085 0x23a431e821906d2 0x19f4466872b0bd6 0x17342e786a7128e) (w 0x2d446f86b91126 0xb84142885b007a 0x210408a80d5080a 0x443dd800f10fa)) (q (w 0xbc4368021115a 0x222c0f388ab0f3e 0x59c4144011802e 0x64411381fd0656) (w 0xcac12d4021832e 0x25c123806103fa 0x4ac44d402f8092 0x8e41fb85210dce))))) (q (q (q (q (w 0xc240fe854f00f2 0x4cc01781970042 0x226a010c0e90fbe 0x297437381dd145e) (w 0x75c013402f91b2 0x21ec196817900fe 0x138c0e8802f10c6 0x99c01081390202)) (q (w 0x21f426d84dd03f2 0x22b42e5806f001e 0x79c455818b036e 0x101402580171116) (w 0x3c43e802910da 0x22ac0c581b7115a 0x4400b888b03ce 0xae40eb87f28043))) (q (q (w 0x84031809105ce 0x222c00780110052 0x1a62007c18b002e 0x22aa008c4a30282) (w 0x75c2b6401783ce 0x552010c8d909f2 0x289449984b7063e 0x2ba453240278202)) (q (w 0xa62b8894f11c2 0x1bf420680190001 0xedc34888b10cca 0xd436486cd119a) (w 0x14ac1b7896d09ae 0x2ed44c1400187e6 0x15c42e5859706b2 0x129c250852b06de)))) (q (q (q (w 0x1be4346872102be 0x43c00089e6805f 0xaec007400193ce 0x1db415f800e806b) (w 0x13040ec403d806a 0x73c2ae870c8087 0x27c23d868715c6 0xe3c00c869d0cd2)) (q (w 0xec1bb81e48093 0x15d456f80a10a12 0x165c2ce859f0566 0x155c5608bb50376) (w 0xee37e838f0092 0x21fa024c25710dd 0x21ec057404b914e 0x186c18f884c80c3))) (q (q (w 0x1db4440878280c7 0x1b6094883480d3 0x1c6439800d111d 0x19a203bc1231085) (w 0x2b045508b0b07d2 0x12e025887280f3 0x12c35080f70091 0x24438404987e2)) (q (w 0x1ee23e800e8097 0x2a0c03d844d0079 0x277c01e407d801e 0x3c03e842f01a6) (w 0x1fe227821680fb 0x8ac2e0853506b9 0x21ec0eb861f07e6 0x2a94197833304da))))))) (q (q (q (q (q (q (w 0x20603e84cb001e 0x1b4403e849913e5 0xd458a87190102 0x342040c00f01ee) (w 0x2c4237818d008e 0xf407680b30136 0x21ec047831d04d6 0x1c4c09c40478b06)) (q (w 0x2db43a584b1007e 0x1b4402387ad0932 0x10bc18e8b150e32 0xf4076800f00fa) (w 0xd40408247108a 0x5f40868138807f 0x19c10e8999003e 0x234c25888630f5a))) (q (q (w 0x2d5c388874b033a 0x14d41f98b150d8a 0x1f4007803d0996 0x210c01a803f0f1e) (w 0x1b401a800f01ee 0x28a00fc00f006a 0x187c007878f00de 0x3c07b85f90996)) (q (w 0xfe01a807d003e 0x3c01f82e10151 0x3dc01a8843003e 0xf4225807b001e) (w 0xfe02e85e6803f 0x3c00f80091089 0x234c01f4047806a 0x1644402403f9212)))) (q (q (q (w 0xfc3658733179a 0x3c11f82c90b96 0x7c03e8a711066 0xd441a8047006a) (w 0x3c03e801f00d6 0xfcc1ba803a803f 0xf4096876f042a 0x7c41d836f107a)) (q (w 0x233438888d3118a 0x1b4434a870f129e 0x171c38b864b0e32 0x7c459807f001e) (w 0xf400780350836 0x20d4007803500ee 0x6a403c401f806a 0x7c069800e8077))) (q (q (w 0xf4225806a803f 0x20da007c00f003e 0xf401a800f089a 0x23841e1400f803e) (w 0x7e38c86950e1e 0x5201ac00f0009 0x2e54010881312ca 0x6640be81f7076a)) (q (w 0x20c42e284e50dce 0xd451a403d801e 0x19bc01d815c807f 0x15c404e8abf1682) (w 0x1c64368870f11c2 0xee1f987170c96 0x3aa012c6e70049 0x171a023c4ad12ca))))) (q (q (q (q (w 0x1dbc3bd805d8076 0x1e1418187610efa 0x3c29a876d001a 0x1b4c3e384c9004a) (w 0x3c05388310556 0xfc01a80690eee 0x123402088a4804b 0x21ec0f4824114ba)) (q (w 0x2d7454b81770a9e 0xa8c14685b70f8e 0x10a40078831014e 0x5429a840f0083) (w 0x29c40982ab01f6 0x19e007883107e6 0x15c441d86e714e5 0x20dc0d380670ade))) (q (q (w 0x3ec2db801508e6 0xaac36987c70546 0x1b43c780a71026 0xd401282bd1062) (w 0x3c01f830301ee 0x1dd415e8076804b 0xd401f80f7004a 0x24e40278916804b)) (q (w 0x22b42b88040807f 0x103c44d80f5019a 0xaac07d885d07e6 0x3c41880a702e2) (w 0x22ac181879f034e 0x3c01280350f02 0x13e0f3888a8083 0x10601288ab0082)))) (q (q (q (w 0x1404020867110f9 0x94455804f004a 0x1f1c023885c80cf 0x5f44bd85e51026) (w 0x139441886e70332 0x11e00780251156 0x241405387c7007d 0x1eec00788ad1156)) (q (w 0x20c4000848d0932 0x21f444d806710b6 0x22ac181879f034e 0xd402380410f02) (w 0x22ac027800f004a 0x200c3ba4001804a 0x25943e14025801e 0xed42f280210f8e))) (q (q (w 0x1394373819903ee 0x6640a184fa807f 0x20c400085df0dce 0x1dbc02e4041801e) (w 0x11c2248776808f 0x177c01e85350ef6 0x10243b0877d0002 0xfa01ec00f1062)) (q (w 0x3c41880010bbe 0x1dec0d580ce807f 0x1e0401e8775007e 0x4201ec001006a) (w 0x92406240118816 0xc7c19782d5010e 0x234c36881b10ec6 0xa24388871910c6)))))) (q (q (q (q (q (w 0x343ba876f0b8e 0x11ea023c00f0ec2 0x16841c78019176a 0x1a5400886fd0952) (w 0x29fc38a87f111a6 0x9c38887190ec6 0xdbc2e3829305be 0x1d8402387770c36)) (q (w 0x1dd4204877b0356 0x1e140068831007e 0xf401a877d0f02 0x1dbc000841b09d2) (w 0x3243164019801e 0x212a013c0c10726 0x3c204403d820a 0x13e0608858807f))) (q (q (w 0x19ea00dc2b30035 0x15ec3bf85970922 0x1dbc2e585710de2 0x130c0ff81f480bb) (w 0x40408487bb063e 0xf6007803c80cf 0xed43e389650041 0x66402081f7039a)) (q (w 0x42ef84e50dce 0x860078831007a 0x9c4470864b00b9 0x2d4436486cf0eb6) (w 0x8c1f9899d059a 0x177c445861f034e 0x15c42fc879f113e 0xfc0008449001e)))) (q (q (q (w 0x8444d80f51062 0x1060078019057a 0xf9c184821b065d 0x29740ee802f041a) (w 0x1eec43185f3059a 0x57c34684ab0402 0x10443e802906de 0x227c3b780010836)) (q (w 0x226c07a8831007a 0x3c00c82bd0042 0x1b5c2f284fc805f 0x4c41a680bf0556) (w 0x2b4a020c00f10be 0x205c043831d04c6 0x94202ec00f0556 0x17407d885d00a2))) (q (q (w 0x154511886314ba 0x3d401e82770082 0x194c1f985c3081e 0x69c4ce80670daa) (w 0xfc3cf84491116 0xbc45680211062 0x1060078019057a 0x1b5c08983b909f9)) (q (w 0x3c1ad8399072a 0x16fc2b2817680a3 0x29740f480870da6 0x16442e805510c6) (w 0x14405f80fb0262 0x194c033804106b6 0x222c0d3899d0daa 0x8420784490b86))))) (q (q (q (q (w 0x20c401f879f007a 0x6415e802f115a 0x1a4400d4041801e 0x1b2436688d3119a) (w 0xdbc5b3899d0d96 0x42c17982aa8037 0xfdc4e3868d017e 0x1eec3ad8a230402)) (q (w 0x222c30d829305be 0x3c1b7889f0036 0x3c30d82de8037 0x69c3ad888b00a3) (w 0x21f4087801b034a 0x1e7c01788ad0082 0x8401f80f51136 0x1dbc00c82bd1062))) (q (q (w 0x1db2000c00f0002 0xbe0008019806a 0x171c38c86d10f79 0x10422488368083) (w 0x20c401f878f106a 0x7c452e4055801e 0x218c0288065108a 0x20ec1b78b610e96)) (q (w 0x1a5402088370042 0x171c3878719129e 0xf401f878f00aa 0xbc000800f1062) (w 0x442040218a6a 0x143c240018042 0x132c22c4005801e 0x1e42010c001006a)))) (q (q (q (w 0x30c1c8402f845e 0x1560d080fe807b 0xa8a02ec00f05e9 0x3c1524065801e) (w 0x1ae00782f280cf 0x3e203bc00f0555 0x3c07d4079801e 0x1f600781c480f7)) (q (w 0x29a03fc00f0519 0x3c0434081801e 0x21e00786d28107 0x1c2a044c00f0de9) (w 0x3c39c408b801e 0x246007878c811b 0x1f1a04ac00f0f55 0x3c3d74097801e))) (q (q (w 0x26e007813c8133 0xc0a04ec00f0525 0x3c409409f801e 0x28e00782428143) (w 0x8c2052c00f0991 0x3c1f040a7801e 0x2ae00782208153 0xbda056c00f0435)) (q (w 0x3c16640af801e 0x2ce00788228163 0x239a05ac00f1061 0x3c44e40b7801e) (w 0x2f6007820e8177 0x6ca061c00f0541 0x3c01640c5801e 0x3360078152805b))))))))) (q (q (q (q (q (q (q (w 0x362068c00f052d 0x174033400f801e 0x35601082c281a7 0x35401082bd1115) (w 0x35444080a881ab 0x1c53f80dc81b3 0x1dfc184895d05aa 0x1c3c38b88e10c96)) (q (w 0x1dec2b885c70a9a 0x1e06c8535006a 0x1c06dc0350f01 0x406c85df018a) (w 0x22aa06cc2bd000f 0xb5404340df9102 0xae46988a10056 0x37e06a80d901bd))) (q (q (w 0x8241c584df142d 0x1a441f5836d169e 0x1cdc32587350dd6 0x49c0eb803081c3) (w 0x174007832f0006 0x37443182068063 0x1cac2f382d5065e 0x172c35689470c96)) (q (w 0x1be409740dd8612 0x2d3c377894f0d2a 0xd3c22d83eb06da 0x37420f84230b4a) (w 0x12343dd80310306 0x2cd418483130622 0x843b78abf0bfe 0x172c2b8889f085e)))) (q (q (q (w 0x443680f501be 0x364003889b025a 0x31c01e83928063 0x234c01586eb117a) (w 0x1ccc39a80e11212 0x15c407a80df0062 0x364436889f1136 0x1c05a876f0002)) (q (w 0x37c2ef80c48063 0x2c1a018c0010062 0xd43b9403d87d6 0x9415e887c818f) (w 0x21b4067886881b3 0x77411e40cf81ea 0x2d8c43183ab001e 0x1c08782011412))) (q (q (w 0xdbc014868d0d4e 0x3d406786a11136 0x36444082c9018a 0x35405a80310002) (w 0x3e025886c800f 0x12014c0711115 0x36c002c009057a 0x271a018c001000e)) (q (w 0x273401c804d0e3a 0x3d444d800b0306 0x67c0168a2307ee 0x1443dd875b0212) (w 0x22b4018812d01de 0x3640148005113e 0x4003800f0042 0x67c51189cc800b))))) (q (q (q (q (w 0x27407e81830f76 0x43c30d80510016 0x222c4568031025a 0x1421784050d42) (w 0x1c0108001001e 0x183c2c1822a800b 0x62003c7f30c22 0x2140534029800a)) (q (w 0xa0c42185cb0efe 0x234c010883702b6 0xb8c18a4031800a 0x1dfc59a8b4b0196) (w 0xe638788e10b96 0x21e428e83730a09 0x20403285b70122 0x1e3c06b80391086))) (q (q (w 0xb441d85710062 0x8441b883d0ede 0x1c4448480b5025a 0x171c38788e1129e) (w 0x1400088330a6a 0xf401b850a8063 0x15c425780b9003e 0x20ec59a88bd0056)) (q (w 0xc4051802d1086 0x234c4a788e10c96 0x1c4438787171212 0x210403685350b8e) (w 0x4419876f016a 0x840028837107a 0x210200fc029085e 0x14000801f1146)))) (q (q (q (w 0x135c47f805a8003 0x7e02e825c800b 0x127c189894314a9 0x5dc43d801f0ec6) (w 0x2f403380a900fe 0xfc02e809f0032 0x7e000803500f2 0x860eb80bd14b9)) (q (w 0x1d843b1849f0fc5 0x1e42014c035003e 0x29b44a88225024a 0xc240fe83f3145a) (w 0x1d1c39e8863065e 0xd43be876f00b6 0x1b4438788e10102 0x1da015c5c70e32))) (q (q (w 0x29400a802d8176 0x6e43bd40318142 0x171c015803b091a 0xc400c80291286) (w 0x1df43b780a90102 0xd400f8761081e 0x124411d40298002 0x178c15a877b0ab6)) (q (w 0x23840188863043e 0xb6c39e88d3129e 0x1c4438782d505c6 0x250c2e3895d0d8a) (w 0x172c00c83050ec6 0x1df400f87610052 0xd43b78773019a 0x1ec016401f8002)))))) (q (q (q (q (q (w 0xaf400f4015802a 0x1e3c3e680408053 0x7c0148843013e 0xa600f88210002) (w 0xaf441c8349173d 0x7e00f80290002 0x52014c07901a5 0x7c12640158142)) (q (w 0x204044401f806a 0xd4c04c87110152 0xd406689430b8e 0x54415e8001003e) (w 0x7e00f841b006a 0x20d400f82bd0049 0xc4c54f401f803e 0xd43c081a1093e))) (q (q (w 0xac03787ba8057 0x1cac36886468057 0x8c05889f10eb6 0x224c2fc861f0056) (w 0x22ac2e580350f02 0x7c42080011116 0x27c01a84588047 0x117c043402b8046)) (q (w 0x147c46288e109be 0x1b242e28381095a 0x15bc2bc889b0d96 0x1543d38013000a) (w 0xc4c17483f301e6 0x216c2fc80151082 0x1e7c0d380811126 0x1eec24f80350f02)))) (q (q (q (w 0x1f5a009c0011116 0x4c43688410626 0x1e0444587bb093e 0x10a009c79f006a) (w 0x103c214846d012a 0x15e42bb802e805b 0xd442a7824109de 0x167c2e884f10bea)) (q (w 0x192c36588c50b92 0xbe1f984d70d9e 0x2dc15780bf00b1 0xe0410f84ad0a3e) (w 0x17f444d856f0b8a 0x238401786010de2 0x1436a86c90ca6 0x224c44f885b09ae))) (q (q (w 0x5401683f3034e 0xe2409840058002 0x194c4a781030f82 0x1c0c37c80bf161a) (w 0x165c575835106ae 0x17d42a78b2f118e 0x15c427083f30b92 0x344223402f8002)) (q (w 0xb042d580610086 0x2042a785530bea 0x29aa018c1b9024e 0x4ac37c894f055a) (w 0xbc0e480310b2e 0x126c0dc889b0ae2 0xb4002848d0922 0x5400182e907e6))))) (q (q (q (q (w 0x224c44f885b081e 0xd43c081a70102 0x1f4a001c0011082 0xc43683f306a6) (w 0x21f444588930026 0x1e7c01180350f02 0xe000801f0056 0x115a002c0ab1155)) (q (w 0xe0018035085e 0x440780010199 0x1602480048027 0x1d8a00fc5bd0115) (w 0xd43b04023806a 0xb601a877c8057 0x17423a801f0051 0x197c03e401f8002))) (q (q (w 0x112441940298c62 0x4449402f80e6 0xde22480028063 0x210a014c01d0051) (w 0xd403482bd0146 0xc00b80398006 0x31c03986fe8077 0x14bc01d82bd006e)) (q (w 0xbc388403d8026 0xc009803d162a 0x11e4436402f8076 0xec0178031006e) (w 0xbc40d8024805f 0x199a012c02f10fa 0xe2017c0250aee 0x1c9401240318692)))) (q (q (q (w 0x14bc01885c6806f 0xa448540318026 0x1cca014c5710886 0xcbc184877f0166) (w 0xb6c171802904da 0x7242a8889f05aa 0xec2e588930a46 0xa600080311082)) (q (w 0xac44a784310d49 0x190c37487210e4e 0x13840148ac9158a 0x172c01285710a46) (w 0xec01888931082 0x15bc0b040298002 0x147c3ad83f700b2 0x25c02285f3017e))) (q (q (w 0x2f40108077010e 0x15aa010c4ad0062 0x12b420083691446 0x1bea01cc0310eb6) (w 0x8dc2cc83110166 0x2fc0f580390ade 0x1fc0d2806700ca 0x9b443180610eb6)) (q (w 0x227c01081fd065e 0x224c2a88025021e 0x1eec29880010062 0xdc17180150142) (w 0x210406d803b05aa 0x1e7c014889b1126 0x40188003003e 0xcbc01081fc806f))))))) (q (q (q (q (q (w 0x7c3cf80150142 0x13a010c0310006 0x16402b835106ae 0x24c3ad8a2314be) (w 0xbc2b784a104d6 0x227c0128915116e 0x404780311126 0x24c0648058805f)) (q (w 0x15bc2fd826b067e 0x940188893113e 0x1e942f940398002 0xfdc3ad80ad0126) (w 0x17f42cb848d07ce 0xc6c129802f0072 0x84041806b011e 0x1e7c44985510b96))) (q (q (w 0x40188003003e 0x218c103859c8043 0x224c2a8802104da 0x1eec29880010062) (w 0x1a44370864b1472 0x1ca432988cd11c2 0x2b2439687210e4e 0x1e7c014889b006e)) (q (w 0xec3b78003003e 0x210406d810f1126 0xe0008031004a 0xc012842f08a9) (w 0xe01880db025a 0xc3ba800d0f09 0xd42838784803f 0xaf400f40218006)))) (q (q (q (w 0x7e001803500da 0x28940df84990fcd 0xfc46288cd0046 0x11c388870f0186) (w 0x644a18b9f0aa2 0x3dc0558035019a 0x26a00cc001001a 0x7403e402380f2)) (q (w 0xff42e9884f0cc6 0x20f43c781a70b12 0x234c3688023057a 0x2e7c2a887110e32) (w 0x2ac00c80130a5e 0x84006801f01ee 0x66001876f001e 0x1eec0df81a10b51))) (q (q (w 0x257c061803f1156 0x406d88930042 0x2bc214808c803b 0x2ca012c0011156) (w 0x1b3c582864b0cea 0x15443de89bf0d96 0x743cf81a7004a 0x224c44f83f30042)) (q (w 0x6400080db05d2 0x2ca00cc003001e 0x220a00ec8d30ba6 0x257c00580ab0046) (w 0x8e0008021001a 0x1cf43e8826f0039 0xb43bb802b00a2 0x4c2a88711006a))))) (q (q (q (q (w 0x14a00ec5350b8e 0x18c3178337046a 0x6f2012c4b7063e 0x1574137836f06d6) (w 0xfdc3e88b610b2e 0x20dc29280510e96 0x154400e82bd0f1e 0x234c34a864b0026)) (q (w 0x1c4438c8717118a 0x8c002801f0b8e 0x3c010800d0a6a 0x6a002c0030032) (w 0xdbc100868f116a 0xba40d288930aa2 0x4c2006c0010eb6 0x23345088219004e))) (q (q (w 0x1a5c34685a50ca6 0x17c0d28b2909da 0x10343124013821e 0xdac34985450516) (w 0x1644e3864d0ca2 0x17c0d28893113e 0x6e000810f0eb6 0x54246806b000d)) (q (w 0x18b446680330832 0x17042a283930d1a 0xcfc4678200800f 0x30400384a906d6) (w 0x4400983570036 0xfdc1748551113e 0x43c006889b00be 0x1d4462802101b6)))) (q (q (q (w 0x46000875b1126 0x222c30d80250f75 0xdac00340138042 0xb1406080c906a2) (w 0x1ad40988b2916c2 0x4c008864f0d1e 0x43c006889b0b82 0xfdc02f844910fa)) (q (w 0x1d6c3cf81a505d2 0x186c02880170016 0x224c06d88411116 0x1dbc00c8005113e) (w 0xc000800f0042 0x240a680da8007 0x1600180210836 0xd4c17483f70099))) (q (w 0x2c3ad81831446 0x4b4449800500a2 0xc20d800901b6 0x10042) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h46 h56 h58 h59 h64 h80 h91 h96 h108 h120 h122 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720464 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4023 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1028,(R (R Z2063 u100 100) u120 120),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z293,Z4132,Z293,Z293⟩,(R Z1231 u120 120),Z2375,Z3613⟩,⟨Z512,Z1544,Z2594,Z3830⟩,⟨Z734,Z1811,Z2849,(R Z3937 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4042,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1073 85),(R (R Z2141 u44 44) u58 58),Z3317⟩,⟨⟨Z370,(R Z4157 u124 124),Z370,Z370⟩,Z1331,Z2394,Z3670⟩,⟨Z545,Z1595,Z2647,Z3873⟩,⟨Z784,(R u101 Z1896 101),(R u57 Z2924 57),Z3959⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4062 u91 91) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1110 85),(R u108 Z2203 108),Z3352⟩,⟨Z460,Z1447,Z2426,Z3737⟩,⟨Z622,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2716 21) 37),Z3897⟩,⟨Z901,Z1958,(R u121 Z3036 121),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4102,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1167 85),(R u101 Z2304 101),Z3491⟩,⟨Z489,Z1519,(R u57 Z2490 57),Z3778⟩,⟨Z683,Z1758,Z2796,Z3918⟩,⟨Z955,(R u101 Z1999 101),Z3167,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4027 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1037 u92 92),(R u57 Z2074 57),Z3247⟩,⟨⟨Z300,Z4136,Z300,Z300⟩,(R u57 Z1248 57),Z2379,Z3642⟩,⟨Z518,Z1553,(R Z2618 u59 59),Z3837⟩,⟨Z761,(R u36 Z1822 36),(R Z2854 u120 120),Z3942⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4047 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1078 21),(R u108 Z2156 108),Z3322⟩,⟨⟨(R Z403 u80 80),Z4161,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1339 u122 122),Z2400,Z3708⟩,⟨(R Z559 u91 91),(R u96 Z1636 96),(R u56 Z2652 56),Z3877⟩,⟨Z792,Z1905,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3963 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4082,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,(R u108 Z2250 108),Z3415⟩,⟨Z470,(R u85 Z1482 85),Z2430,Z3758⟩,⟨Z648,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2742 85) 101),Z3901⟩,⟨Z920,(R u37 Z1970 37),Z3105,(R Z3985 u91 91)⟩⟩,⟨⟨⟨Z178,Z4117,Z178,Z178⟩,(R u85 Z1171 85),Z2325,Z3517⟩,⟨Z496,(R u96 Z1529 96),Z2541,Z3784⟩,⟨Z703,Z1765,(R Z2801 u120 120),(R Z3922 u20 20)⟩,⟨Z968,(R u36 Z2016 36),(R (R Z3183 u46 46) u58 58),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4032 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u121 Z2096 121),Z3261⟩,⟨⟨Z333,Z4143,Z333,Z333⟩,(R u121 Z1280 121),Z2385,Z3654⟩,⟨Z528,Z1571,Z2627,Z3859⟩,⟨(R Z772 u80 80),(R (R u36 Z1844 36) u44 44),(R u56 Z2865 56),Z3948⟩⟩,⟨⟨⟨Z87,(R Z4052 u91 91),Z87,Z87⟩,(R u21 Z1085 21),Z2181,Z3330⟩,⟨(R u1 Z408 1),Z1352,Z2406,Z3715⟩,⟨(R Z587 u44 44),(R u96 (R Z1654 u92 92) 96),(R u56 (R u36 Z2659 36) 56),Z3881⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1935 101),(R u121 Z2938 121),Z3970⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4088,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1140 21),(R (R u108 (R Z2270 u100 100) 108) u124 124),Z3436⟩,⟨Z476,(R u85 Z1493 85),(R (R Z2457 u44 44) u46 46),Z3762⟩,⟨(R Z665 u69 69),(R u36 Z1724 36),(R u56 Z2764 56),Z3908⟩,⟨Z925,Z1983,(R u57 Z3117 57),Z3992⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4123,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u56 Z1198 56),Z2365,Z3525⟩,⟨Z500,Z1536,(R Z2565 u58 58),Z3816⟩,⟨(R Z718 u80 80),(R u36 Z1774 36),(R u56 Z2811 56),Z3927⟩,⟨(R Z983 u91 91),(R u56 Z2025 56),(R Z3206 u122 122),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4037,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1064 85),Z2112,(R u96 Z3294 96)⟩,⟨⟨Z344,Z4149,Z344,Z344⟩,(R u28 Z1300 28),Z2389,Z3661⟩,⟨Z533,(R u96 Z1583 96),Z2643,Z3863⟩,⟨Z778,(R u101 Z1891 101),(R (R u56 Z2881 56) u64 64),Z3953⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4057 u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1106 85),(R (R Z2194 u44 44) u59 59),Z3337⟩,⟨(R u65 Z441 65),(R u28 Z1397 28),Z2420,Z3721⟩,⟨(R (R Z612 u80 80) u92 92),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R (R (R Z2694 u100 100) u120 120) u124 124),Z3885⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1939 101),(R u121 Z2942 121),Z3976⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4094,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1156 85),(R (R u108 (R Z2275 u100 100) 108) u124 124),Z3458⟩,⟨Z480,Z1507,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3773⟩,⟨(R Z670 u69 69),Z1737,(R u56 Z2768 56),Z3913⟩,⟨Z932,(R u101 Z1995 101),(R u121 Z3138 121),Z3998⟩⟩,⟨⟨⟨Z287,Z4127,Z287,Z287⟩,(R u96 Z1219 96),Z2371,Z3569⟩,⟨Z504,(R u96 Z1540 96),(R Z2589 u122 122),Z3826⟩,⟨(R Z723 u80 80),Z1791,(R u56 Z2815 56),Z3932⟩,⟨Z1021,(R u56 Z2031 56),Z3211,(R Z4017 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4024 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1031,Z2064,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z294 u69 69),Z4133,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1235,Z2376,Z3620⟩,⟨Z515,Z1545,Z2613,Z3832⟩,⟨Z736,(R Z1813 u100 100),Z2850,Z3938⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4043,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R Z1075 u69 69) 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3318⟩,⟨⟨Z385,Z4158,Z385,Z385⟩,(R (R Z1336 u92 92) u122 122),Z2395,Z3672⟩,⟨Z547,Z1599,(R u56 Z2648 56),Z3874⟩,⟨Z786,(R u101 Z1898 101),(R u57 Z2925 57),Z3960⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4063 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1111 85),(R u108 Z2204 108),Z3401⟩,⟨Z463,(R u21 Z1449 21),Z2427,Z3739⟩,⟨(R Z639 u5 5),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2719 21) 37),Z3898⟩,⟨Z903,(R u37 Z1960 37),(R u121 Z3037 121),(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z172,Z4114,Z172,Z172⟩,(R u85 Z1168 85),(R u101 Z2311 101),Z3496⟩,⟨Z491,Z1520,Z2511,Z3780⟩,⟨(R Z694 u46 46),(R Z1760 u100 100),Z2797,Z3919⟩,⟨Z956,(R u101 Z2000 101),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4028 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1039 u92 92),(R u57 Z2076 57),Z3258⟩,⟨⟨Z309,(R Z4138 u124 124),Z309,Z309⟩,(R u57 Z1251 57),Z2381,Z3645⟩,⟨Z519,Z1566,(R Z2619 u59 59),Z3840⟩,⟨Z762,(R (R u36 Z1839 36) u44 44),(R Z2855 u120 120),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4048,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),(R u108 Z2158 108),Z3325⟩,⟨⟨(R Z404 u80 80),(R Z4165 u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1340 u92 92) u122 122),Z2401,Z3710⟩,⟨(R Z564 u91 91),(R u96 Z1641 96),(R u56 (R u36 Z2653 36) 56),Z3878⟩,⟨Z795,(R u37 Z1908 37),(R u121 Z2935 121),Z3964⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4084,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1130 21),(R u108 Z2253 108),Z3424⟩,⟨Z472,(R u85 Z1487 85),Z2435,Z3759⟩,⟨Z650,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2745 85) 101),(R Z3902 u91 91)⟩,⟨Z922,(R u37 Z1971 37),(R u57 Z3106 57),(R Z3986 u91 91)⟩⟩,⟨⟨⟨Z179,Z4119,Z179,Z179⟩,Z1180,Z2358,Z3519⟩,⟨Z497,(R u96 Z1530 96),Z2547,Z3787⟩,⟨Z706,(R u36 Z1770 36),(R Z2802 u120 120),Z3923⟩,⟨Z969,(R u56 (R u36 Z2017 36) 56),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4033 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),(R u121 Z2100 121),Z3262⟩,⟨⟨Z334,(R Z4145 u124 124),Z334,Z334⟩,Z1288,Z2386,Z3656⟩,⟨Z530,Z1572,Z2632,Z3860⟩,⟨(R Z773 u80 80),(R u37 (R Z1888 u5 5) 37),(R u56 Z2872 56),Z3950⟩⟩,⟨⟨⟨Z88,(R Z4054 u91 91),Z88,Z88⟩,(R u85 Z1103 85),Z2188,Z3331⟩,⟨(R u1 Z411 1),Z1353,Z2414,Z3716⟩,⟨(R u108 Z595 108),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u36 Z2661 36),Z3882⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1936 101),(R u121 Z2939 121),Z3971⟩⟩,⟨⟨⟨Z139,Z4090,Z139,Z139⟩,(R u21 Z1141 21),(R (R u108 Z2272 108) u124 124),Z3439⟩,⟨Z477,Z1496,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3763⟩,⟨(R Z666 u69 69),(R u36 Z1726 36),(R u56 Z2765 56),Z3909⟩,⟨Z926,(R u101 Z1986 101),(R u57 Z3118 57),Z3995⟩⟩,⟨⟨⟨Z258,Z4124,Z258,Z258⟩,(R (R Z1203 u20 20) u32 32),Z2367,Z3546⟩,⟨Z501,(R u96 Z1537 96),(R Z2567 u58 58),Z3817⟩,⟨(R Z719 u80 80),(R u36 Z1775 36),(R u56 Z2812 56),Z3929⟩,⟨(R Z988 u91 91),(R u56 (R u36 Z2028 36) 56),(R Z3207 u122 122),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4039,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1065 85),Z2117,(R u96 Z3300 96)⟩,⟨⟨Z346,(R Z4151 u124 124),Z346,Z346⟩,(R u28 Z1302 28),Z2390,Z3663⟩,⟨Z539,(R u96 Z1587 96),Z2644,Z3864⟩,⟨Z779,(R u101 Z1892 101),(R (R u56 Z2884 56) u64 64),Z3954⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4058 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),(R (R Z2195 u44 44) u59 59),Z3339⟩,⟨(R u65 Z443 65),(R u28 Z1398 28),Z2421,Z3722⟩,⟨Z618,Z1659,(R (R (R Z2698 u100 100) u120 120) u124 124),Z3886⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1940 101),(R u121 Z2943 121),(R Z3978 u124 124)⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4097 u124 124),(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1157 85),(R u37 Z2287 37),Z3467⟩,⟨Z481,Z1510,(R u108 Z2467 108),Z3774⟩,⟨Z671,Z1755,Z2770,(R Z3915 u124 124)⟩,⟨Z934,(R u101 Z1996 101),(R u121 Z3143 121),Z3999⟩⟩,⟨⟨⟨Z288,Z4128,Z288,Z288⟩,Z1220,Z2372,Z3570⟩,⟨Z505,(R u96 Z1541 96),(R Z2591 u122 122),Z3827⟩,⟨Z724,Z1808,Z2823,Z3933⟩,⟨Z1022,Z2046,Z3231,(R (R Z4018 u20 20) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4025 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1034,(R u57 Z2067 57),Z3245⟩,⟨⟨(R Z296 u69 69),Z4134,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1239 57),Z2377,Z3632⟩,⟨Z516,Z1546,(R Z2615 u59 59),Z3833⟩,⟨Z747,(R Z1814 u100 100),Z2851,Z3939⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4044,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,(R u108 Z2147 108),Z3319⟩,⟨⟨(R Z400 u80 80),Z4159,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1337 u92 92) u122 122),Z2398,Z3680⟩,⟨Z551,(R Z1605 u91 91),Z2649,Z3875⟩,⟨Z788,(R u101 Z1901 101),(R u57 Z2926 57),Z3961⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4064 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1112 85),(R u108 Z2205 108),Z3410⟩,⟨Z466,(R u85 Z1475 85),Z2428,Z3752⟩,⟨Z645,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2720 21) 37),Z3899⟩,⟨(R Z904 u20 20),(R u37 Z1961 37),(R u121 Z3039 121),Z3983⟩⟩,⟨⟨⟨Z173,Z4115,Z173,Z173⟩,(R u85 Z1169 85),(R u101 Z2317 101),Z3500⟩,⟨Z492,(R Z1521 u32 32),(R u121 Z2516 121),Z3782⟩,⟨(R Z697 u46 46),(R Z1761 u100 100),Z2798,Z3920⟩,⟨(R Z957 u20 20),Z2009,(R (R Z3180 u58 58) u64 64),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4029 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1040 u92 92),(R u57 Z2080 57),Z3259⟩,⟨⟨Z331,Z4139,Z331,Z331⟩,(R u121 Z1268 121),Z2382,Z3652⟩,⟨Z520,Z1569,Z2621,Z3854⟩,⟨Z768,(R (R u36 Z1842 36) u44 44),(R Z2856 u120 120),Z3944⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4049,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1082 21),(R Z2168 u122 122),Z3327⟩,⟨⟨(R Z405 u80 80),(R Z4166 u124 124),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u28 Z1346 28),Z2402,Z3712⟩,⟨Z565,(R u96 Z1647 96),(R u36 Z2655 36),Z3879⟩,⟨(R Z798 u32 32),(R u37 Z1911 37),(R u121 Z2936 121),(R Z3965 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4085,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1131 21),(R u108 Z2256 108),Z3432⟩,⟨Z474,(R u85 Z1488 85),Z2444,Z3760⟩,⟨Z656,Z1712,(R u101 (R u85 Z2746 85) 101),Z3905⟩,⟨Z923,(R u37 Z1972 37),(R u57 Z3111 57),Z3990⟩⟩,⟨⟨⟨Z181,(R Z4121 u124 124),Z181,Z181⟩,Z1182,Z2361,Z3521⟩,⟨Z498,Z1532,(R Z2562 u58 58),Z3789⟩,⟨Z715,(R u36 Z1771 36),(R Z2803 u120 120),(R Z3924 u91 91)⟩,⟨Z972,(R u56 Z2019 56),Z3199,(R Z4011 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4034 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1061 85),(R u121 Z2102 121),Z3263⟩,⟨⟨Z335,Z4146,Z335,Z335⟩,Z1294,Z2387,Z3658⟩,⟨Z531,Z1573,Z2641,Z3861⟩,⟨(R Z774 u80 80),(R u101 Z1889 101),(R u56 Z2875 56),Z3951⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4055 u91 91),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1104 85),(R (R Z2191 u44 44) u59 59),Z3333⟩,⟨Z429,Z1358,Z2416,Z3718⟩,⟨(R u108 Z600 108),(R u96 (R Z1656 u80 80) 96),(R u56 (R u36 Z2664 36) 56),Z3883⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1937 101),(R u121 Z2940 121),Z3972⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,(R u21 Z1142 21),(R (R u108 (R Z2273 u100 100) 108) u124 124),Z3447⟩,⟨Z478,Z1500,(R (R Z2459 u46 46) u64 64),Z3764⟩,⟨(R Z668 u69 69),(R u36 Z1727 36),(R u56 Z2766 56),Z3910⟩,⟨Z927,(R u101 Z1987 101),(R u121 Z3132 121),Z3996⟩⟩,⟨⟨⟨Z262,Z4125,Z262,Z262⟩,(R u96 Z1213 96),Z2368,Z3551⟩,⟨Z502,(R u96 Z1538 96),Z2586,Z3824⟩,⟨(R Z720 u80 80),Z1782,(R u56 Z2813 56),Z3930⟩,⟨Z1016,(R u36 Z2029 36),(R Z3209 u122 122),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4040,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1066 85),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u96 Z3306 96)⟩,⟨⟨(R Z349 u69 69),Z4152,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1313 u58 58),Z2391,Z3665⟩,⟨Z542,(R u96 Z1588 96),Z2645,Z3866⟩,⟨Z781,(R u101 Z1894 101),(R (R u56 Z2885 56) u64 64),Z3956⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4059 u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1108 85),(R u108 Z2198 108),Z3341⟩,⟨Z455,(R u28 Z1404 28),Z2424,Z3733⟩,⟨Z619,(R u37 (R u1 Z1666 1) 37),Z2700,Z3895⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1941 101),(R u121 Z2944 121),Z3979⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4098 u124 124),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1159 85),(R u37 Z2290 37),Z3475⟩,⟨Z486,Z1517,(R u108 Z2473 108),Z3775⟩,⟨Z674,Z1756,Z2771,Z3916⟩,⟨Z936,(R u101 Z1997 101),(R u121 Z3144 121),Z4000⟩⟩,⟨⟨⟨Z290,(R Z4130 u124 124),Z290,Z290⟩,(R u96 Z1222 96),Z2373,Z3579⟩,⟨Z507,(R u96 Z1542 96),(R Z2592 u122 122),Z3828⟩,⟨Z730,Z1809,Z2824,Z3934⟩,⟨Z1025,(R (R Z2058 u100 100) u120 120),(R (R Z3232 u59 59) u64 64),(R Z4020 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4026 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1036 u92 92),(R u57 Z2070 57),Z3246⟩,⟨⟨(R Z298 u69 69),Z4135,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1245 57),Z2378,Z3635⟩,⟨Z517,Z1551,(R Z2616 u59 59),Z3835⟩,⟨Z749,(R u36 Z1819 36),Z2852,Z3940⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4045,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1077 21),(R u108 Z2154 108),Z3321⟩,⟨⟨(R Z401 u80 80),Z4160,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1338 u92 92) u122 122),Z2399,Z3707⟩,⟨Z556,(R u96 Z1634 96),(R u36 Z2650 36),Z3876⟩,⟨Z790,(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z3962⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4081,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1128,Z2222,Z3412⟩,⟨Z469,(R u85 Z1481 85),Z2429,Z3756⟩,⟨Z647,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),(R Z3900 u20 20)⟩,⟨(R Z906 u20 20),(R u37 Z1969 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3984⟩⟩,⟨⟨⟨Z175,Z4116,Z175,Z175⟩,(R u85 Z1170 85),(R u101 Z2322 101),Z3501⟩,⟨Z495,(R u96 Z1527 96),Z2537,Z3783⟩,⟨Z702,(R Z1762 u100 100),Z2799,Z3921⟩,⟨(R Z959 u20 20),Z2011,(R (R (R Z3181 u46 46) u58 58) u64 64),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4031 u20 20) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1041 u92 92),(R u121 Z2093 121),Z3260⟩,⟨⟨Z332,Z4140,Z332,Z332⟩,(R u121 Z1271 121),Z2383,Z3653⟩,⟨Z522,Z1570,Z2626,Z3858⟩,⟨(R Z771 u80 80),(R (R u36 Z1843 36) u44 44),(R u56 Z2862 56),(R Z3945 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4051 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1083 21),Z2170,Z3328⟩,⟨⟨Z406,Z4167,Z406,Z406⟩,(R u28 Z1347 28),Z2404,Z3713⟩,⟨Z576,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u56 Z2658 56),Z3880⟩,⟨Z830,(R Z1931 u46 46),(R u121 Z2937 121),Z3968⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4086,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1133 21),(R u108 Z2262 108),Z3433⟩,⟨Z475,(R u85 Z1490 85),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3761⟩,⟨Z657,(R u36 Z1723 36),Z2753,Z3907⟩,⟨Z924,(R u37 Z1974 37),(R u57 Z3112 57),Z3991⟩⟩,⟨⟨⟨Z184,Z4122,Z184,Z184⟩,(R u56 Z1192 56),Z2362,Z3524⟩,⟨Z499,Z1533,(R Z2563 u58 58),Z3791⟩,⟨Z717,(R u36 Z1773 36),Z2806,Z3926⟩,⟨Z981,(R u36 Z2024 36),(R Z3205 u122 122),(R Z4012 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4036,Z35,Z35⟩,(R u85 Z1062 85),(R u121 Z2106 121),Z3293⟩,⟨⟨Z343,Z4147,Z343,Z343⟩,(R u28 Z1299 28),Z2388,Z3660⟩,⟨Z532,(R u96 Z1582 96),Z2642,Z3862⟩,⟨(R Z775 u80 80),(R u101 Z1890 101),(R (R u56 Z2880 56) u64 64),Z3952⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4056 u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1105 85),(R (R Z2193 u44 44) u59 59),Z3335⟩,⟨(R u65 Z437 65),(R Z1367 u59 59),Z2418,Z3719⟩,⟨(R u108 Z606 108),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2677,Z3884⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1938 101),(R u121 Z2941 121),Z3973⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4093,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1144 21),(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3452⟩,⟨Z479,Z1506,(R (R Z2460 u44 44) u64 64),Z3769⟩,⟨(R Z669 u69 69),(R u36 Z1728 36),(R u56 Z2767 56),Z3911⟩,⟨Z929,(R u101 Z1988 101),(R u121 Z3137 121),Z3997⟩⟩,⟨⟨⟨Z284,Z4126,Z284,Z284⟩,(R u96 Z1216 96),Z2369,Z3566⟩,⟨Z503,(R u96 Z1539 96),(R Z2588 u122 122),Z3825⟩,⟨(R Z721 u80 80),Z1785,(R u56 Z2814 56),Z3931⟩,⟨Z1018,(R u56 (R u36 Z2030 36) 56),(R Z3210 u122 122),Z4016⟩⟩⟩,⟨⟨⟨⟨Z61,Z4041,Z61,Z61⟩,(R u85 Z1068 85),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R Z352 u69 69),(R Z4156 u124 124),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1319,Z2392,Z3668⟩,⟨Z543,(R u96 Z1589 96),Z2646,Z3868⟩,⟨Z782,(R u101 Z1895 101),(R u57 Z2923 57),(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4060 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1109 85),(R u108 Z2201 108),Z3351⟩,⟨Z459,(R u28 Z1410 28),Z2425,Z3735⟩,⟨Z621,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37),Z3896⟩,⟨Z883,Z1957,(R (R u121 Z2945 121) u122 122),Z3980⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4100,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1166 85),(R Z2299 u46 46),Z3488⟩,⟨Z488,Z1518,Z2488,Z3776⟩,⟨Z677,Z1757,Z2778,Z3917⟩,⟨Z954,(R u101 Z1998 101),Z3158,Z4001⟩⟩,⟨⟨⟨Z291,Z4131,Z291,Z291⟩,(R u96 Z1225 96),Z2374,Z3598⟩,⟨Z510,Z1543,(R Z2593 u122 122),Z3829⟩,⟨Z731,Z1810,Z2832,Z3935⟩,⟨Z1027,(R (R Z2062 u100 100) u120 120),(R (R Z3233 u59 59) u64 64),(R Z4021 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
